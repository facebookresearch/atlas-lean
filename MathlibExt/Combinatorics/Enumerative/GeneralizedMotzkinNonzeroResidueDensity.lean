/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP
public import MathlibExt.Data.Set.Density
import all MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPSymmetricConstantTermZeroDensityFormula
import all MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPMotzkinZeroDensity
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nonzero residues of generalized Motzkin numbers

For an odd prime $p$ with $p\nmid a$, assume that none of the first $p$ central trinomial
coefficients vanish modulo $p$, and that their residues generate the unit group. Kohen's
digit product then gives a walk on that group. Here mixing follows at a fixed block length:
removing one occurrence of each unit contracts the *average* of a mean-zero observable.
For Motzkin numbers, the relation with three consecutive trinomial coefficients lets the prefix
factor out except for the two largest
length-$k$ suffixes. Their proportion is at most $2/p^k$. The two exceptional final digits are
counted by alternating carry states, using Kohen's reflected digit criteria.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
[INTEGERS 26 (2026), A22](https://math.colgate.edu/~integers/aa22/aa22.pdf#page=13),
Proposition 4 (pp. 8–9), Proposition 5 (p. 10), Corollary 3 (p. 11), and Theorem 3
(pp. 13–14). The fixed-block cancellation proves convergence here without invoking a
Markov-chain convergence theorem.
-/

namespace MetaMathlibExt.DigitAverages
open Finset Filter
open scoped Topology

private def total (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ range N, f n

private def Small (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N, |total f N| ≤ ε * N + C

private lemma small_limit {f} (hf : Small f) :
    Tendsto (fun N : ℕ => total f N / N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨C, bound⟩ := hf (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp
    (tendsto_const_div_atTop_nhds_zero_nat C)).2 (ε / 2) (by linarith))
  refine ⟨max K 1, fun N hN => ?_⟩
  have pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos pos]
  calc _ ≤ (ε / 2 * N + C) / N := div_le_div_of_nonneg_right (bound N) pos.le
       _ = ε / 2 + C / N := by field_simp
       _ < _ := by linarith [hK N (by omega)]

private lemma sum_blocks (f : ℕ → ℝ) (B N : ℕ) :
    total f (N * B) = ∑ q ∈ range N, ∑ d ∈ range B, f (q * B + d) := by
  induction N with
  | zero => simp [total]
  | succ N ih =>
    unfold total at *; rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private lemma block_bound (f : ℕ → ℝ) {B : ℕ} (hp : 0 < B) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ n, |f n| ≤ K) (ε C : ℝ) (he : 0 ≤ ε)
    (blocks : ∀ q, |total f (q * B)| ≤ ε * (q * B : ℕ) + C) :
    ∀ N, |total f N| ≤ ε * N + (C + B * K) := by
  intro N
  let q := N / B; let d := N%B
  have decomp : q * B + d = N := Nat.div_add_mod' ..
  have tail : |∑ i ∈ range d, f (q * B + i)| ≤ (B : ℝ) * K := by
    calc _ ≤ ∑ i ∈ range d, |f (q * B + i)| := abs_sum_le_sum_abs ..
         _ ≤ ∑ _ ∈ range d, K := sum_le_sum fun _ _ => hb _
         _ ≤ _ := by
           simp only [sum_const, card_range, nsmul_eq_mul]
           gcongr; exact (Nat.mod_lt _ hp).le
  have cut : ((q * B : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : q * B ≤ N)
  have sum : total f N = total f (q * B) + ∑ i ∈ range d, f (q * B + i) := by
    rw [← decomp]; exact sum_range_add ..
  rw [sum]; exact (abs_add_le ..).trans (by linarith [blocks q, mul_le_mul_of_nonneg_left cut he])

private lemma norm_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (M : ℝ)
    (le : ∀ i ∈ s, |w i| ≤ M) : |∑ i ∈ s, w i| ≤ s.card * M := by
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum le).trans_eq (by simp))

private lemma mixing {G : Type*} [CommGroup G] [Fintype G]
    (p : ℕ) (hp : 1 < p) (f : ℕ → G) (f0 : f 0 = 1)
    (digits : ∀ k q d, d < p ^ k → f (q * p ^ k + d) = f q * f d)
    (gen : Subgroup.closure {g | ∃ d < p, f d = g} = ⊤)
    (w : G → ℝ) (hw : ∑ g, w g = 0) (K : ℝ) (hK : 0 ≤ K) (wb : ∀ g, |w g| ≤ K) :
    Small (fun n => w (f n)) := by
  classical
  have onto : Function.Surjective f := by
    let S : Submonoid G := { carrier := Set.range f, one_mem' := ⟨0, f0⟩, mul_mem' := by
                              rintro _ _ ⟨q, rfl⟩ ⟨d, rfl⟩
                              have hd : d < p ^ (d + 1) := by
                                exact (Nat.lt_succ_self d).trans (Nat.lt_pow_self hp)
                              exact ⟨_, digits _ _ _ hd⟩ }
    have sub : Submonoid.closure {g | ∃ d < p, f d = g} ≤ S :=
      Submonoid.closure_le.mpr fun g ⟨d, _, eq⟩ => ⟨d, eq⟩
    rw [← Subgroup.closure_toSubmonoid_of_finite, gen] at sub
    exact fun g => sub (show g ∈ (⊤ : Subgroup G).toSubmonoid by trivial)
  choose rep hrep using onto
  let k := univ.sup rep + 1
  let B := p ^ k
  have hB : 0 < B := pow_pos (by omega) _
  have mem (g : G) : rep g ∈ range B := by
    have h := Finset.le_sup (f := rep) (mem_univ g)
    apply mem_range.mpr
    have hh : univ.sup rep < p ^ (univ.sup rep + 1) := by
      exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp)
    exact lt_of_le_of_lt h hh
  let s := univ.image rep
  have rsub : s ⊆ range B := by intro d hd; obtain ⟨g, _, rfl⟩ := mem_image.mp hd; exact mem g
  let m := (range B \ s).card
  have lt : m < B := by
    have h := card_sdiff_of_subset rsub
    have nonempty : s.Nonempty := ⟨rep 1, mem_image_of_mem _ (mem_univ _)⟩
    dsimp [m]; rw [h, card_range]; have := card_pos.mpr nonempty; omega
  let step (v : G → ℝ) (g : G) := ∑ d ∈ range B, v (g * f d)
  have zero (v : G → ℝ) (hv : ∑ g, v g = 0) : ∑ g, step v g = 0 := by
    dsimp only [step]; rw [sum_comm]; apply sum_eq_zero; intro d _
    exact (Equiv.sum_comp (Equiv.mulRight (f d)) v).trans hv
  have contract (v : G → ℝ) (hv : ∑ g, v g = 0) (M : ℝ) (vm : ∀ g, |v g| ≤ M) (g : G) :
      |step v g| ≤ m * M := by
    have eqn : ∑ d ∈ s, v (g * f d) = 0 := by
      dsimp only [s]
      rw [sum_image (g := rep) (by intro a _ b _ e; simpa only [hrep] using congrArg f e)]
      simp only [hrep]; exact (Equiv.sum_comp (Equiv.mulLeft g) v).trans hv
    have cut := sum_sdiff (f := fun d => v (g * f d)) rsub
    rw [eqn, add_zero] at cut
    rw [show step v g = _ from cut.symm]; exact norm_sum _ _ M (fun d _ => vm _)
  have iter (j : ℕ) (v : G → ℝ) (hv : ∑ g, v g = 0) (M : ℝ) (vm : ∀ g, |v g| ≤ M) (g : G) :
      |∑ d ∈ range (B ^ j), v (g * f d)| ≤ (m : ℝ) ^ j * M := by
    induction j generalizing v M with
    | zero => simpa [f0] using vm g
    | succ j ih =>
      have eqn : (∑ d ∈ range (B ^ (j + 1)), v (g * f d)) =
          ∑ q ∈ range (B ^ j), step v (g * f q) := by
        rw [pow_succ, ← total, sum_blocks]; apply sum_congr rfl; intro q _
        apply sum_congr rfl; intro d hd; rw [digits k q d (mem_range.mp hd), mul_assoc]
      rw [eqn]; exact (ih (step v) (zero v hv) _ (contract v hv M vm)).trans_eq (by ring)
  intro ε he
  have posB : (0 : ℝ) < B := by exact_mod_cast hB
  have ratio : (m : ℝ) / B < 1 := (div_lt_one posB).mpr (by exact_mod_cast lt)
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (m : ℝ) / B) ratio).mul_const K
  rw [zero_mul] at tend
  obtain ⟨j, hj⟩ := ((tendsto_order.mp tend).2 ε he).exists
  let L := B ^ j
  have small : (m : ℝ) ^ j * K ≤ ε * L := by
    dsimp only [L]; push_cast
    rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos posB j)] at hj; linarith
  refine ⟨_, block_bound _ (pow_pos hB j) K hK (fun _ => wb _) ε 0 he.le ?_⟩
  intro q; change |total (fun n => w (f n)) (q * L)| ≤ ε * (q * L : ℕ) + 0
  rw [sum_blocks, Nat.cast_mul, add_zero]
  have bound (u : ℕ) : |∑ d ∈ range L, w (f (u * L + d))| ≤ ε * L := by
    have scale : L = p ^ (k * j) := by simp [L, B, pow_mul]
    have heq : (∑ d ∈ range L, w (f (u * L + d))) = ∑ d ∈ range (B ^ j), w (f u * f d) := by
      apply sum_congr rfl; intro d hd
      rw [scale, digits _ _ _ (by simpa only [← scale, mem_range] using hd)]
    rw [heq]; exact (iter j w hw K wb (f u)).trans small
  exact (norm_sum (range q) _ (ε * L) (fun u _ => bound u)).trans_eq (by rw [card_range]; ring)

-- The two largest suffixes can carry when either of two successive shifts is taken.
-- Their contribution is uniformly bounded by two columns, irrespective of the prefix.
private lemma discard_two (p : ℕ) (hp : 1 < p) (v : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (bound : ∀ n, |v n| ≤ K)
    (good : ∀ k d, d + 2 < p ^ k → Small (fun q => v (q * p ^ k + d))) : Small v := by
  classical
  intro ε he
  have power := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp : (1 : ℝ) < p)
  have grow := power.eventually_ge_atTop (4 * K / ε)
  obtain ⟨k, hk⟩ := grow.exists
  let B := p ^ k
  have hB : 0 < B := pow_pos (by omega) _
  have tiny : 2 * K ≤ (ε / 2) * B := by
    have g : 4 * K ≤ (p : ℝ) ^ k * ε := (div_le_iff₀ he).mp hk
    dsimp [B]; push_cast; linarith
  let S := range (B - 2)
  let T := range B \ S
  have sub : S ⊆ range B := range_mono (Nat.sub_le ..)
  have sizes : S.card ≤ B := by simpa using card_le_card sub
  have sizeT : T.card ≤ 2 := by simp [T, card_sdiff_of_subset sub, S]; omega
  have per (d : S) := good k d.val
    (by have := mem_range.mp d.prop; change d.val < B - 2 at this; omega)
  choose C hC using fun d : S => per d (ε / 2) (by linarith)
  let A := ∑ d : S, C d
  refine ⟨_, block_bound v hB K hK bound ε A he.le ?_⟩
  intro q
  let col (d : ℕ) := total (fun i => v (i * B + d)) q
  have sum : total v (q * B) = (∑ d ∈ T, col d) + ∑ d ∈ S, col d := by
    rw [sum_blocks, sum_comm]; exact (sum_sdiff (f := col) sub).symm
  have err : |∑ d ∈ T, col d| ≤ (q : ℝ) * (2 * K) := by
    have cap (d : ℕ) : |col d| ≤ (q : ℝ) * K := by
      simpa only [col, total, card_range] using
        norm_sum (range q) _ K (fun i _ => bound (i * B + d))
    exact (norm_sum _ _ _ (fun d _ => cap d)).trans (by
      have hc : (T.card : ℝ) ≤ 2 := by exact_mod_cast sizeT
      calc _ ≤ 2 * ((q : ℝ) * K) := by gcongr
           _ = _ := by ring)
  have main : |∑ d ∈ S, col d| ≤ (q : ℝ) * (ε / 2 * B) + A := by
    rw [← sum_attach S col]
    calc _ ≤ ∑ d ∈ S.attach, |col d.val| := abs_sum_le_sum_abs ..
         _ ≤ ∑ d ∈ S.attach, (ε / 2 * q + C d) := sum_le_sum fun d _ => hC d q
         _ ≤ _ := by
           rw [sum_add_distrib, sum_const, card_attach, nsmul_eq_mul]
           have sz : (S.card : ℝ) ≤ B := by exact_mod_cast sizes
           change _ + A ≤ _
           linarith [mul_le_mul_of_nonneg_right sz (by positivity : 0 ≤ ε / 2 * (q : ℝ))]
  rw [sum, Nat.cast_mul]; exact (abs_add_le ..).trans (by
    linarith [mul_le_mul_of_nonneg_left tiny (Nat.cast_nonneg q)])

end MetaMathlibExt.DigitAverages

namespace MetaMathlibExt
namespace KohenResidues
open Finset Filter DigitAverages
open scoped Topology

-- The integer obtained by appending k maximal digits to u.
private def trail (p k u : ℕ) := u * p ^ k + (p ^ k - 1)

private lemma trail_add {p : ℕ} (hp : 0 < p) (i j u : ℕ) :
    trail p i (trail p j u) = trail p (j + i) u := by
  have hi := pow_pos hp i; have hj := pow_pos hp j; have hij := pow_pos hp (j + i)
  unfold trail
  have eq1 := Nat.sub_add_cancel (show 1 ≤ p ^ j from hj)
  have eq2 := Nat.sub_add_cancel (show 1 ≤ p ^ i from hi)
  have eq3 := Nat.sub_add_cancel (show 1 ≤ p ^ (j + i) from hij)
  rw [pow_add] at *
  nlinarith [congrArg (· * p ^ i) eq1]

private lemma resolve_trail {p : ℕ} (hp : 1 < p) (u : ℕ) :
    ∃ q m k, m < p - 1 ∧ u = trail p k (q * p + m) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have rem := Nat.mod_lt u (by omega : 0 < p)
    have div := Nat.div_add_mod' u p
    by_cases last : u%p = p - 1
    · have pos : 0 < u := by
        by_contra! bad
        have e : u = 0 := by omega
        simp [e] at last; omega
      obtain ⟨q, m, k, hm, eq⟩ := ih (u / p) (Nat.div_lt_self pos hp)
      refine ⟨q, m, k + 1, hm, ?_⟩
      rw [← trail_add (by omega : 0 < p), ← eq]; simp only [trail, pow_one]; omega
    · exact ⟨u / p, u%p, 0, by omega, by simp [trail, div]⟩

-- Two alternating carry states. All but the last digit resolve the state;
-- two consecutive maximal digits return it to the original state.
private lemma tail_limit (p : ℕ) (hp : 1 < p) (J : ℕ → Prop) [DecidablePred J]
    (D : ℕ → ℕ → Prop) [∀ k, DecidablePred (D k)]
    (resolve : ∀ q m k, m < p - 1 → (J (trail p k (q * p + m)) ↔ D k m))
    (period : ∀ k m, D (k + 2) m ↔ D k m) :
    Tendsto (fun N : ℕ => (Nat.count J N : ℝ) / N) atTop
      (𝓝 (((p : ℝ) * Nat.count (D 0) (p - 1) + Nat.count (D 1) (p - 1)) / ((p : ℝ) ^ 2 - 1))) := by
  let G u := J (trail p 1 u)
  apply two_state_count_limit p hp J G _ _
  · intro u m hm; simpa [trail] using resolve u m 0 hm
  · simp [G, trail]
  · exact fun u m hm => resolve u m 1 hm
  · intro u; obtain ⟨q, m, k, hm, rfl⟩ := resolve_trail hp u
    change J (trail p 1 (trail p k (q * p + m) * p + (p - 1))) ↔ _
    rw [show trail p k (q * p + m) * p + (p - 1) = trail p 1 (trail p k (q * p + m))
        by simp [trail]]
    rw [trail_add (by omega), trail_add (by omega), resolve q m _ hm, resolve q m _ hm]
    exact period k m

private lemma count_reflect (N : ℕ) (D : ℕ → Prop) [DecidablePred D] :
    Nat.count (fun i => D (N - 1 - i)) N = Nat.count D N := by
  simp only [Nat.count_eq_card_filter_range]
  apply card_bij (fun i _ => N - 1 - i)
  · intro i hi; obtain ⟨lt, mem⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp lt; omega), mem⟩
  · intro i hi j hj eq; have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1; omega
  · intro j hj; obtain ⟨lt, mem⟩ := mem_filter.mp hj; have := mem_range.mp lt
    have eqn : N - 1 - (N - 1 - j) = j := by omega
    exact ⟨_, mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [eqn]; exact mem⟩, eqn⟩

private lemma disc_nonzero (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hn : ¬(centralTrinomial a b (p - 1) ≡ 0 [ZMOD p])) : ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p]) := by
  let : Fact p.Prime := ⟨hp⟩
  have sym := centralTrinomial_mod_prime_symmetry a b p 0 hp hp2 (Nat.zero_le _)
  simp only [Nat.sub_zero, centralTrinomial_zero, mul_one] at sym
  rw [← ZMod.intCast_eq_intCast_iff] at sym hn ⊢
  push_cast at *; intro eqn; rw [eqn, zero_pow (by omega)] at sym; exact hn sym

-- The expected contribution of a suffix is zero when its Motzkin value vanishes and
-- one uniform share otherwise. Evaluate this average on blocks ending in a fixed digit.
private lemma suffix_count (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p])) (hn : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p])) :
    let Z := fun n => generalizedMotzkin a b n ≡ 0 [ZMOD p]
    let D := fun k m => b * centralTrinomial a b m ≡
      centralTrinomial a b (p - 1) ^ (k + 1) * centralTrinomial a b (m + 1) [ZMOD p]
    Tendsto (fun N : ℕ => (Nat.count Z (N * p) : ℝ) / N) atTop
      (𝓝 ((Nat.count Z (p - 2) : ℝ) + 2 * ((p : ℝ) * Nat.count (D 0) (p - 1) +
          Nat.count (D 1) (p - 1)) / ((p : ℝ) ^ 2 - 1))) := by
  intro Z D
  have disc := disc_nonzero a b p hp hp2 (hn _ (by omega))
  have square := centralTrinomial_prime_minus_one_sq a b p hp disc
  have per (k m) : D (k + 2) m ↔ D k m := by
    unfold D
    rw [show k + 2 + 1 = k + 1 + 2 by omega, pow_add]
    simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_pow] at square ⊢
    push_cast at square; rw [square, mul_one]
  let J (r u : ℕ) := Z (u * p + r)
  have lo := tail_limit p hp.one_lt (J (p - 2)) D (fun q m k hm =>
    generalizedMotzkin_zero_digit_prime_minus_two a b p q m k _ hp hp2 ha disc hn hm rfl) per
  have hi := tail_limit p hp.one_lt (J (p - 1)) (fun k m => D k (p - 2 - m)) (fun q m k hm =>
    generalizedMotzkin_zero_digit_prime_minus_one a b p q m k _ hp hp2 ha disc hn hm rfl)
    (fun k m => per k _)
  have mirror (k) : Nat.count (fun m => D k (p - 2 - m)) (p - 1) = Nat.count (D k) (p - 1) :=
    by simpa only [show p - 1 - 1 = p - 2 by omega] using count_reflect (p - 1) (D k)
  rw [mirror, mirror] at hi
  have eqn (N) : Nat.count Z (N * p) =
      N * Nat.count Z (p - 2) + Nat.count (J (p - 2)) N + Nat.count (J (p - 1)) N := by
    rw [count_by_last_digit]
    let count (r : ℕ) := Nat.count (J r) N
    change (∑ r ∈ range p, count r) = _
    conv_lhs => arg 1; rw [show p = p - 2 + 1 + 1 by omega]
    rw [sum_range_succ, sum_range_succ, show p - 2 + 1 = p - 1 by omega]
    apply congrArg (· + count (p - 1)); apply congrArg (· + count (p - 2))
    dsimp only [count, J]
    have small (d) (hd : d < p - 2) : (fun q => Z (q * p + d)) = fun _ : ℕ => Z d := by
      funext q
      exact propext (generalizedMotzkin_zero_digit_below_prime_minus_two a b p q d _
        hp hp2 disc hn hd rfl)
    calc _ = ∑ d ∈ range (p - 2), if Z d then N else 0 := by
                apply sum_congr rfl; intro d hd; simp only [Nat.count_eq_card_filter_range]
                have eq (u) := congrFun (small _ (mem_range.mp hd)) u
                by_cases h : Z d <;> simp [eq, h]
         _ = _ := by simp [Nat.count_eq_card_filter_range, ← sum_filter, mul_comm]
  have h := (tendsto_const_nhds (x := (Nat.count Z (p - 2) : ℝ))).add lo |>.add hi
  convert h.congr' (f₂ := fun N : ℕ => (Nat.count Z (N * p) : ℝ) / N) (by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [eqn]; push_cast; field_simp) using 1; ring_nf

-- Remove the two suffixes for which n + 1 or n + 2 crosses the end of a p-adic block.
-- For every other suffix the central trinomial relation factors out the prefix.
private lemma no_carry (a b : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ha : ¬(a ≡ 0 [ZMOD p]))
    (k q d : ℕ) (hd : d + 2 < p ^ k) :
    (generalizedMotzkin a b (q * p ^ k + d) : ZMod p) =
      (centralTrinomial a b q : ZMod p) * generalizedMotzkin a b d := by
  let : Fact p.Prime := ⟨hp⟩
  have hₐ : (a : ZMod p) ≠ 0 := by
    simpa only [← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using ha
  have h₂ : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  let f (u : ℕ) : ZMod p := centralTrinomial a b u
  have app (v) (hv : v < p ^ k) : f (q * p ^ k + v) = f q * f v := by
    have eq := digitAppend_mul_pow_add hp.pos (centralTrinomial_zero a b)
      (centralTrinomial_append_digit a b hp) k q v hv
    simpa only [f, ← ZMod.intCast_eq_intCast_iff, Int.cast_mul] using eq
  have rel (n) := congrArg (Int.castRingHom (ZMod p))
    (generalizedMotzkin_centralTrinomial_relation a b n)
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, Int.coe_castRingHom] at rel
  change ∀ n, 2 * (a : ZMod p) ^ 2 * (generalizedMotzkin a b n : ZMod p) =
    (4 * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2) *
      f n + 2 * (b : ZMod p) * f (n + 1) - f (n + 2) at rel
  apply mul_left_cancel₀ (mul_ne_zero h₂ (pow_ne_zero 2 hₐ))
  rw [rel, show q * p ^ k + d + 1 = q * p ^ k + (d + 1) by omega,
    show q * p ^ k + d + 2 = q * p ^ k + (d + 2) by omega,
    app d (by omega), app (d + 1) (by omega), app _ hd]
  linear_combination - (f q) * rel d

private noncomputable def score {p : ℕ} (z v : ZMod p) : ℝ :=
  (if v = z then 1 else 0) - (if v = 0 then 0 else 1 / ((p - 1 : ℕ) : ℝ))

private lemma discrepancy (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p])) (hn : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p]))
    (gen : Subgroup.closure {u : (ZMod p)ˣ | ∃ r < p, (u : ZMod p) =
      (centralTrinomial a b r : ZMod p)} = ⊤)
    (z : ZMod p) (hz : z ≠ 0) : Small (fun n => score z (generalizedMotzkin a b n)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have ne (n) : (centralTrinomial a b n : ZMod p) ≠ 0 := by
    simpa only [← ZMod.intCast_eq_intCast_iff, Int.cast_zero] using
      centralTrinomial_mod_prime_ne_zero a b p n hp hn
  let f n := Units.mk0 (centralTrinomial a b n : ZMod p) (ne n)
  have f0 : f 0 = 1 := Units.ext (by simp [f, centralTrinomial_zero])
  have app (k q d) (hd : d < p ^ k) : f (q * p ^ k + d) = f q * f d := by
    apply Units.ext
    simpa only [f, Units.val_mk0, Units.val_mul, ← ZMod.intCast_eq_intCast_iff, Int.cast_mul] using
      digitAppend_mul_pow_add hp.pos (centralTrinomial_zero a b)
        (centralTrinomial_append_digit a b hp) k q d hd
  have generates : Subgroup.closure {g | ∃ d < p, f d = g} = ⊤ := by
    convert gen using 2; ext g; constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, eq⟩; exact ⟨r, hr, Units.ext eq.symm⟩
  let M n : ZMod p := generalizedMotzkin a b n
  let K : ℝ := 1 + 1 / ((p - 1 : ℕ) : ℝ)
  have pos : 0 < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have bound (v : ZMod p) : |score z v| ≤ K := by
    simp only [score, K]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [one_div_pos.mpr pos]
  apply discard_two p hp.one_lt _ K (by dsimp [K]; positivity) (fun n => bound _)
  intro k d hd
  let w (g : (ZMod p)ˣ) := score z (g.val * M d)
  have balance : ∑ g, w g = 0 := by
    by_cases zero : M d = 0
    · simp [w, zero, score, hz.symm]
    · let dest := Units.mk0 z hz * (Units.mk0 (M d) zero)⁻¹
      have iff' (g : (ZMod p)ˣ) : (g : ZMod p) * M d = z ↔ g = dest := by
        change _ ↔ g = Units.mk0 z hz * (Units.mk0 (M d) zero)⁻¹
        rw [eq_mul_inv_iff_mul_eq]; constructor
        · intro e; exact Units.ext e
        · exact fun e => congrArg Units.val e
      have card : Fintype.card (ZMod p)ˣ = p - 1 := by
        simp [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      simp only [w, score, iff', mul_ne_zero (Units.ne_zero _) zero, ite_false, sum_sub_distrib]
      simp [card, ne_of_gt pos]
  have res := mixing p hp.one_lt f f0 app generates w balance K
    (by dsimp [K]; positivity) (fun g => bound _)
  simpa only [w, f, Units.val_mk0, M, no_carry a b hp hp2 ha k _ d hd] using res

end KohenResidues
open KohenResidues DigitAverages Finset Filter
open scoped Topology
/-- **Density of each nonzero residue among generalized Motzkin numbers modulo $p$.** For integers
$a$, $b$ let $T_r$ and $M_r$ be the constant terms of $(a x^{-1} + b + a x)^r$ and of
$(a x^{-1} + b + a x)^r (1 - x^2)$, the generalized central trinomial coefficients and generalized
Motzkin numbers. Let $p > 2$ be a prime with $a \not\equiv 0 \pmod p$ such that
$T_r \not\equiv 0 \pmod p$ for every $r < p$, and suppose that the residues of $T_0, \dots, T_{p-1}$
generate the unit group $(\mathbb{Z}/p\mathbb{Z})^\times$. Put
$$
D_0 = \frac{N_1}{p} + \frac{2 N_2}{(p - 1)(p + 1)} + \frac{2 N_3}{(p - 1) p (p + 1)},
$$
where $N_1$ is the number of $r < p - 2$ with $M_r \equiv 0 \pmod p$, $N_2$ is the number of
$m < p - 1$ with $b T_m \equiv T_{p-1} T_{m+1} \pmod p$, and $N_3$ is the number of $m < p - 1$
with $b T_m \equiv T_{m+1} \pmod p$. Then for every nonzero residue $z$ modulo $p$, the set of
natural numbers $n$ with $M_n \equiv z \pmod p$ has natural density $(1 - D_0)/(p - 1)$.

The hypothesis $a \not\equiv 0 \pmod p$ is implicit in the source, which cancels $2a^2$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Theorem 3. -/
public theorem generalizedMotzkin_nonzero_density
    (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p]))
    (hnonzero : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p]))
    (hgenerate : Subgroup.closure
      {u : (ZMod p)ˣ | ∃ r < p,
        (u : ZMod p) = (centralTrinomial a b r : ZMod p)} = ⊤)
    (z : ZMod p) (hz : z ≠ 0) :
    let D₀ :=
      ((((Finset.range (p - 2)).filter
          (fun r => generalizedMotzkin a b r ≡ 0 [ZMOD p])).card : ℝ) /
          (p : ℝ) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡
            centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡ centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)))
    ({n | (generalizedMotzkin a b n : ZMod p) = z} : Set ℕ).HasDensity
      ((1 - D₀) / ((p - 1 : ℕ) : ℝ)) := by
  classical
  let M (n : ℕ) : ZMod p := generalizedMotzkin a b n
  let Z (n : ℕ) := generalizedMotzkin a b n ≡ 0 [ZMOD p]
  let H (n : ℕ) := M n = z
  let g : ℝ := ((p - 1 : ℕ) : ℝ)
  have gp : 0 < g := by dsimp only [g]; exact_mod_cast (by omega : 0 < p - 1)
  have eqz (n) : M n = 0 ↔ Z n := by simp only [M, Z, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  have sum (N : ℕ) : total (fun n => score z (M n)) N =
      (Nat.count H N : ℝ) - ((N : ℝ) - Nat.count Z N) / g := by
    have split (n) : score z (M n) = (if H n then 1 else 0) - (1 - (if Z n then 1 else 0)) / g := by
      simp only [score, H, eqz, g]; by_cases h : Z n <;> simp [h]
    simp only [total, split, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, sum_const, card_range,
      nsmul_eq_mul, mul_one,
      sum_boole, Nat.count_eq_card_filter_range]
  have balanced := small_limit (discrepancy a b p hp hp2 ha hnonzero hgenerate z hz)
  have grow : Tendsto (fun N : ℕ => N * p) atTop atTop := by
    apply tendsto_atTop.mpr; intro n; filter_upwards [eventually_ge_atTop n] with N hN
    exact hN.trans (Nat.le_mul_of_pos_right N hp.pos)
  have err := (balanced.comp grow).mul_const (p : ℝ)
  let D (k m : ℕ) := b * centralTrinomial a b m ≡
    centralTrinomial a b (p - 1) ^ (k + 1) * centralTrinomial a b (m + 1) [ZMOD p]
  let A : ℝ := Nat.count Z (p - 2)
  let B : ℝ := Nat.count (D 0) (p - 1)
  let C : ℝ := Nat.count (D 1) (p - 1)
  let L := A + 2 * ((p : ℝ) * B + C) / ((p : ℝ) ^ 2 - 1)
  have freq : Tendsto (fun N : ℕ => (Nat.count Z (N * p) : ℝ) / N) atTop (𝓝 L) :=
    suffix_count a b p hp hp2 ha hnonzero
  have cc : Tendsto (fun N : ℕ => (Nat.count H (N * p) : ℝ) / N) atTop (𝓝 (((p : ℝ) - L) / g)) := by
    have comb := err.add ((tendsto_const_nhds (x := (p : ℝ))).sub freq |>.div_const g)
    simp only [zero_mul, zero_add] at comb
    apply comb.congr'; filter_upwards [eventually_ge_atTop 1] with N hN
    change total (fun n => score z (M n)) (N * p) / ((N * p : ℕ) : ℝ) * p +
      ((p : ℝ) - (Nat.count Z (N * p) : ℝ) / N) / g = _
    have ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have pp : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [sum, Nat.cast_mul]; field_simp; ring
  have res := density_of_counts_at_multiples H p hp.pos _ cc
  have sq := centralTrinomial_prime_minus_one_sq a b p hp
    (disc_nonzero a b p hp hp2 (hnonzero _ (by omega)))
  have b0 (m) : D 0 m ↔ b * centralTrinomial a b m ≡
      centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1) [ZMOD p] := by simp [D]
  have b1 (m) : D 1 m ↔ b * centralTrinomial a b m ≡ centralTrinomial a b (m + 1) [ZMOD p] := by
    simp only [D, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_mul, Int.cast_one] at sq ⊢
    rw [sq, one_mul]
  convert res using 1
  dsimp only [L, A, B, C, Z]
  simp only [Nat.count_eq_card_filter_range, b0, b1]
  have pp : (p : ℝ) > 2 := by exact_mod_cast hp2
  dsimp [g]; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have pos1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have pos2 : (p : ℝ) + 1 ≠ 0 := by linarith
  have base : (p : ℝ) ≠ 0 := by linarith
  rw [show (p : ℝ) ^ 2 - 1 = ((p : ℝ) - 1) * (p + 1) by ring]
  field_simp [pos1, pos2, base]; ring

end MetaMathlibExt
