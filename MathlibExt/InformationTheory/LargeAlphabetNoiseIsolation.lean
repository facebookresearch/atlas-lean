/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Probability.BernoulliProductTail
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic

/-!
# From fixed error positions to reliable communication on a large alphabet

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.5, Theorem 7.5.1, pp. 147–151; §7.6, Exercise 7.21(1)–(2), p. 158; the theorem gives
asymptotic fixed-mask isolation and the exercise asks for shell and qSC consequences; here
agreement-mask counting gives finite bounds for a specified unique-ball decoder, uniformly in
the transmitted word. -/

public section

namespace MathlibExt.InformationTheory.LargeAlphabetNoiseIsolation

open Finset PMF MeasureTheory Real Filter Topology
open MathlibExt.Probability.Combinatorics.RandomSubset MathlibExt.Probability.BernoulliProductTail

variable {n b : ℕ}
private abbrev Word (n b : ℕ) := Fin n → Fin (b + 1)

/-- **Substitution on specified positions.** For an alphabet of $b + 1$ symbols, transmit $c$ of
length $n$. At each position of $S$ replace its symbol by the alternative indexed by $v_i$;
there are $b$ alternatives excluding the transmitted symbol. Leave the other positions unchanged.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.5, Theorem 7.5.1, pp. 147–151; the source fixes the unchanged positions and samples errors of
exact weight ρn; here the changed set is specified instead, with each replacement indexed among
the q−1 alternatives to the input symbol. -/
def replaceAt (c : Fin n → Fin (b + 1)) (S : Finset (Fin n)) (v : Fin n → Fin b) (i : Fin n) :=
  if i ∈ S then (c i).succAbove (v i) else c i

/-- **Unique closed-ball decoder.** For a finite code $C$ of length $n$ over $b + 1$ symbols and
natural radius $e$, return the sole word within Hamming distance $e$ of the received word, or
report failure if the list is empty or has several members. No linearity is required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§§7.5–7.6, Theorem 7.5.1, pp. 147–151, and Exercise 7.21, p. 158; isolation means no rival lies
in the received ball; here the decoder returns the unique word in the closed ball and fails on
ties or an empty list. -/
def decode (C : Finset (Fin n → Fin (b + 1))) (e : ℕ) (y : Fin n → Fin (b + 1)) :=
  let L := C.filter fun x ↦ hammingDist y x ≤ e
  if L.card = 1 then some (∑ x ∈ L, x) else none

private def diff (x y : Word n b) := univ.filter fun i ↦ x i ≠ y i
private theorem outside (x y : Word n b) (S : Finset (Fin n)) (h : ∀ i ∉ S, x i = y i) :
    hammingDist x y ≤ S.card := card_le_card (s := diff x y) fun i hi ↦ by
  by_contra hs; exact (mem_filter.mp hi).2 (h i hs)

private def misses (C : Finset (Word n b)) (c : Word n b) (S : Finset (Fin n)) (e : ℕ) :=
  univ.filter fun v : Fin n → Fin b ↦ decode C e (replaceAt c S v) ≠ some c

private theorem fixed_count (C : Finset (Word n b)) {c : Word n b} (hc : c ∈ C)
    {d e g : ℕ} (hgap : e + g < d) (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (S : Finset (Fin n)) (hS : S.card ≤ e) : (misses C c S e).card ≤ 2^n * b^(n-g) := by
  let E (B : Finset (Fin n)) := univ.filter fun v : Fin n → Fin b ↦ B.card ≤ e ∧
    ∃ x ∈ C, x ≠ c ∧ ∀ i ∉ B, x i = replaceAt c S v i
  have sub : misses C c S e ⊆ univ.biUnion E := by
    intro v hv
    let y := replaceAt c S v
    let L := C.filter fun x ↦ hammingDist y x ≤ e
    have hcy : c ∈ L := mem_filter.mpr ⟨hc,
      (outside y c S fun i hi ↦ by simp [y,replaceAt,hi]).trans hS⟩
    have hex : ∃ x ∈ L, x ≠ c := by
      by_contra! hu
      have h1 := eq_singleton_iff_unique_mem.mpr ⟨hcy,hu⟩
      apply (mem_filter.mp hv).2
      change (if L.card = 1 then some (∑ x ∈ L, x) else none) = some c
      simp [h1]
    obtain ⟨x,hx,hne⟩ := hex
    exact mem_biUnion.mpr ⟨diff y x, mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2,
      x, (mem_filter.mp hx).1, hne, fun i hi ↦ Eq.symm (by simpa [diff, y] using hi)⟩⟩
  have count (B : Finset (Fin n)) : (E B).card ≤ b ^ (n - g) := by
    rcases (E B).eq_empty_or_nonempty with hem | ⟨v,hv⟩
    · simp [hem]
    obtain ⟨hB,x,hx,hne,hxv⟩ := (mem_filter.mp hv).2
    have hxoff (i : Fin n) (hi : i ∉ B ∪ (S \ B)) : x i = c i := by
      have hb : i ∉ B := fun h ↦ hi (mem_union_left _ h)
      have hs : i ∉ S := fun h ↦ hi (mem_union_right _ (mem_sdiff.mpr ⟨h,hb⟩))
      simpa [replaceAt,hs] using hxv i hb
    have hsize := (hd x hx c hc hne).trans ((outside x c _ hxoff).trans (card_union_le ..))
    obtain ⟨K,hK,hg⟩ := exists_subset_card_eq (show g ≤ (S \ B).card by omega)
    let f (v : Fin n → Fin b) (i : ↥(Kᶜ)) := v i
    have inj : Set.InjOn f (E B : Set (Fin n → Fin b)) := by
      intro v hv w hw he
      obtain ⟨_,x,hx,_,hvx⟩ := (mem_filter.mp hv).2
      obtain ⟨_,z,hz,_,hwz⟩ := (mem_filter.mp hw).2
      have eq : x = z := by
        by_contra ne
        have hout (i : Fin n) (hi : i ∉ B ∪ K) : x i = z i := by
          have hb : i ∉ B := fun h ↦ hi (mem_union_left _ h)
          have hk : i ∉ K := fun h ↦ hi (mem_union_right _ h)
          have hval : v i = w i := congrFun he ⟨i,mem_compl.mpr hk⟩
          rw [hvx i hb, hwz i hb]; simp only [replaceAt, hval]
        have h := (hd x hx z hz ne).trans ((outside x z _ hout).trans (card_union_le ..)); omega
      funext i; by_cases hi : i ∈ K
      · obtain ⟨hs,hb⟩ := mem_sdiff.mp (hK hi)
        apply (Fin.succAbove_right_injective (p := c i))
        simpa [replaceAt,hs] using (hvx i hb).symm.trans ((congrFun eq i).trans (hwz i hb))
      · exact congrFun he ⟨i,mem_compl.mpr hi⟩
    have hh := card_le_card_of_injOn f (t := univ) (fun _ _ ↦ mem_univ _) inj
    simpa [card_compl,hg] using hh
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun B _ ↦ count B).trans_eq
    (by simp)))

/-- **Fixed-mask isolation for every separated code.** Over $b + 1\ge2$ symbols, let $C$ be any
length-$n$ code with pairwise distance at least $d\le n$. Fix $c\in C$, radius $e$, an error
support $S$ of size at most $e$, and $g$ with $e+g<d$. Independently choose a uniform wrong
symbol on each position of $S$. The probability of not recovering $c$ is at most $2^n/b^g$.
Choices on unchanged positions in the displayed uniform table are ignored and cancel from
the fraction. This holds for each individual support, hence also for a uniform weight shell.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.5, Theorem 7.5.1, pp. 147–151; §7.6, Exercise 7.21(1), p. 158; the theorem gives a q^{−Ω(εn)}
exceptional fraction for fixed support, large q and ρ≤δ−ε; here the explicit bound is 2ⁿ/(q−1)^g
for any changed set of size ≤e when e+g<d≤n. -/
theorem fixed_support [NeZero b] (C : Finset (Fin n → Fin (b + 1))) {c} (hc : c ∈ C)
    {d e g : ℕ} (hdn : d ≤ n) (hgap : e + g < d)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) (S : Finset (Fin n)) (hS : S.card ≤ e) :
    ((univ.filter (fun v : Fin n → Fin b ↦ decode C e (replaceAt c S v) ≠ some c)).card : ℝ) /
      (b : ℝ)^n ≤ 2^n / (b : ℝ)^g := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  rw [div_le_div_iff₀ (pow_pos hb _) (pow_pos hb _)]
  have h := Nat.mul_le_mul_right (b^g) (fixed_count C hc hgap hd S hS)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (show g ≤ n by omega)] at h
  exact_mod_cast h

/-- **Uniform weight-shell error bound.** Transmit any member of a length-$n$ code of distance
at least $d\le n$ over $b+1$ symbols. Choose a uniform $w$-element error support and uniform
wrong symbols on that support. If $w\le e$ and $e+g<d$, the shell-averaged probability of
failure of the radius-$e$ decoder is at most $2^n/b^g$. All supports here have the same number
$b^w$ of distinct received words, so this also samples uniformly among words at distance $w$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.21(1), p. 158; the exercise asks for exponential isolation on the uniform
weight-ρn shell; here averaging fixed-mask counts gives 2ⁿ/(q−1)^g for shell weight w≤e and
e+g<d. -/
theorem shell_error_le [NeZero b] (C : Finset (Fin n → Fin (b + 1))) {c} (hc : c ∈ C)
    {d e g w : ℕ} (hdn : d ≤ n) (hgap : e + g < d) (hw : w ≤ e)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard w,
      ((univ.filter fun v : Fin n → Fin b ↦ decode C e (replaceAt c S v) ≠ some c).card : ℝ) /
        (b : ℝ)^n) / n.choose w ≤ 2^n / (b : ℝ)^g := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega : w ≤ n)))).mpr
  apply (sum_le_sum fun S hS ↦ fixed_support C hc hdn hgap hd S
    ((mem_powersetCard.mp hS).2.trans_le hw)).trans_eq
  simp [mul_comm]

private def supp (z : Fin n → Bool) := univ.filter fun i ↦ z i = true

/-- **Output PMF of the symmetric substitution channel.** For $b + 1\ge2$ symbols and input
$c$ of length $n$, draw independent Bernoulli-$p$ error indicators, $0\le p\le1$. At each
selected position choose uniformly among the $b$ symbols different from the original, using
independent replacement choices; the conditional output elsewhere is exactly the input.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.21(2), p. 158; the exercise asks for reliable qSC communication when relative
distance exceeds crossover p by ε; here the output PMF draws independent Bernoulli-p changes and
independent uniform wrong symbols. -/
noncomputable def channel [NeZero b] (p : unitInterval) (c : Fin n → Fin (b + 1)) :
    PMF (Fin n → Fin (b + 1)) :=
  (randomSubsetLaw fun _ : Fin n ↦ p).toPMF.bind fun z ↦
    (uniformFintype (Fin n → Fin b)).map (replaceAt c (supp z))

private theorem mixture [NeZero b] (p : unitInterval) (c : Word n b) (E : Set (Word n b))
    [DecidablePred (· ∈ E)] :
    ((channel p c).toOuterMeasure E).toReal = ∑ z : Fin n → Bool,
      (randomSubsetLaw fun _ : Fin n ↦ p).real {z} *
      ((univ.filter (fun v : Fin n → Fin b ↦ replaceAt c (supp z) v ∈ E)).card : ℝ) /
        (b : ℝ)^n := by
  classical
  rw [channel, toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply sum_congr rfl; intro z _
    rw [toOuterMeasure_map_apply, toOuterMeasure_uniformFintype_apply, Measure.toPMF_apply,
      ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast
    rw [mul_div_assoc, measureReal_def]; congr 4
    ext v; simp
  · intro z _; apply ENNReal.mul_ne_top (PMF.apply_ne_top _ z)
    rw [toOuterMeasure_map_apply, toOuterMeasure_uniformFintype_apply]
    exact ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- **Finite maximal block error on the symmetric channel.**
Let $C$ be any length-$n>0$ code over $b + 1\ge2$ symbols with pairwise distance at least $d\le
n$. Use a closed decoding radius $e=\lfloor rn\rfloor$, where the crossover probability satisfies
$0\le p<r\le1$. For each transmitted word, if $e+g<d$, the block error is at most
$\exp(-2n(r-p)^2)+2^n/b^g$. The mask tail uses independent Bernoulli indicators, not a bound on
worst-case substitutions. The bound $r\le1$ keeps the radius at most $n$; the proof does not use
it.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.21(2), p. 158; the exercise asks for reliable qSC communication when relative
distance exceeds crossover p by ε; here e=⌊rn⌋, p<r≤1 and e+g<d give each word error
≤exp(−2n(r−p)²)+2ⁿ/(q−1)^g; r≤1 only bounds the radius. -/
theorem channel_error_le [NeZero b] (C : Finset (Fin n → Fin (b + 1))) (hn : 0 < n)
    (p : unitInterval) {r : ℝ} (hpr : (p : ℝ) < r) (_hr : r ≤ 1) {g d : ℕ} (hdn : d ≤ n)
    (hgap : ⌊r * n⌋₊ + g < d) (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    ∀ c ∈ C, ((channel p c).toOuterMeasure {y | decode C ⌊r * n⌋₊ y ≠ some c}).toReal ≤
      exp (-2 * n * (r-p)^2) + 2^n / (b : ℝ)^g := by
  intro c hc
  let ν := randomSubsetLaw (fun _ : Fin n ↦ p)
  let e := ⌊r * n⌋₊
  let a := (2 : ℝ)^n / (b : ℝ)^g
  let B := univ.filter fun z : Fin n → Bool ↦ e < (supp z).card
  have ht := measureReal_sum_ge_le_exp (fun _ : Fin n ↦ p) p (r*n) (fun _ ↦ le_rfl)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hpr.le) (Nat.cast_nonneg n)])
  have hsub : (B : Set (Fin n → Bool)) ⊆ {z | r*n ≤ ∑ i, coordVar i z} := by
    intro z hz
    have hw : (∑ i, coordVar i z) = ((supp z).card : ℝ) := sum_boole ..
    rw [Set.mem_ofPred_eq, hw]; exact le_of_lt (lt_of_not_ge (fun h ↦
      (not_le.mpr (mem_filter.mp hz).2) (Nat.le_floor h)))
  have htail : ν.real B ≤ exp (-2 * n * (r-p)^2) := by
    have hn' := (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
    exact (measureReal_mono (μ := ν) hsub (measure_ne_top _ _)).trans
      (ht.trans_eq (by congr 1; field_simp))
  let w (z : Fin n → Bool) := ν.real {z}
  have hmask (z : Fin n → Bool) : ((misses C c (supp z) e).card : ℝ) / (b : ℝ)^n ≤
      (if z ∈ B then 1 else 0) + a := by
    by_cases hz : z ∈ B
    · rw [ite_eq_left hz]; apply le_trans (b := (1 : ℝ))
      · apply (div_le_one (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) n)).mpr
        exact_mod_cast (card_le_univ (misses C c (supp z) e)).trans_eq (by simp)
      · have ha : 0 ≤ a := by dsimp [a]; positivity
        linarith
    · rw [ite_eq_right hz, zero_add]; exact fixed_support C hc hdn hgap hd _ (by simpa [B] using hz)
  rw [mixture]
  calc _ ≤ ∑ z, w z * ((if z ∈ B then 1 else 0) + a) := by
           apply sum_le_sum; intro z _; rw [mul_div_assoc]
           exact mul_le_mul_of_nonneg_left (hmask z) measureReal_nonneg
       _ = ν.real B + a := by
           simp only [mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_one, mul_zero, sum_ite_mem,
             univ_inter, w, sum_measureReal_singleton]; simp [ν]
       _ ≤ _ := add_le_add htail le_rfl

/-- **Exponential maximal-error reliability with distance slack.** Fix crossover probability
$p\in[0,1]$, a gap $\varepsilon>0$ with $p+\varepsilon\le1$, and alphabet size $b+1\ge2$
with $(\varepsilon/4)\ln b>\ln2$. Some $a>0$ works for all sufficiently large lengths $n$,
for every (possibly nonlinear) code of relative distance at least $p+\varepsilon$, and for
every transmitted codeword. Decoding at radius $\lfloor(p+\varepsilon/2)n\rfloor$ has block
error probability at most $2\exp(-an)$ under the memoryless symmetric substitution PMF.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§7.6, Exercise 7.21(2), p. 158; the exercise asks for reliable qSC communication when relative
distance exceeds crossover p by ε; here (ε/4)ln(q−1)>ln 2 and p+ε≤1 suffice for eventual maximal
error ≤2exp(−an) at radius ⌊(p+ε/2)n⌋ for some a>0. -/
theorem exponential_reliability [NeZero b] (p : unitInterval) {ε : ℝ} (hε : 0 < ε)
    (hδ : (p : ℝ) + ε ≤ 1) (hb : log 2 < ε / 4 * log b) :
    ∃ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ C : Finset (Fin n → Fin (b + 1)),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ((p : ℝ) + ε) * n ≤ hammingDist x y) →
      ∀ c ∈ C, ((channel p c).toOuterMeasure
        {y | decode C ⌊((p : ℝ) + ε / 2) * n⌋₊ y ≠ some c}).toReal ≤ 2 * exp (-a * n) := by
  let r := (p : ℝ) + ε / 2
  let a := min (2 * (r - p)^2) (ε / 4 * log b - log 2)
  have hr : (p : ℝ) < r := by dsimp [r]; linarith
  have hpos : 0 < 2 * (r - p)^2 := by have := sub_pos.mpr hr; positivity
  refine ⟨a, lt_min hpos (sub_pos.mpr hb), ?_⟩
  filter_upwards [eventually_gt_atTop ⌈4 / ε⌉₊] with n hn
  intro C hd c hc
  have hn' : (4 : ℝ) / ε < n := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn)
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let d := ⌈((p : ℝ) + ε) * n⌉₊
  let g := ⌈ε / 4 * n⌉₊
  have hd' (x) (hx : x ∈ C) (y) (hy : y ∈ C) (hne : x ≠ y) : d ≤ hammingDist x y :=
    Nat.ceil_le.mpr (hd x hx y hy hne)
  have hdn : d ≤ n := Nat.ceil_le.mpr (by nlinarith [mul_le_mul_of_nonneg_right hδ hnR])
  have hgap : ⌊r * n⌋₊ + g < d := by
    have hfloor := Nat.floor_le (mul_nonneg (p.2.1.trans hr.le) hnR)
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ ε / 4 * (n : ℝ) by positivity)
    have hdlo := Nat.le_ceil (((p : ℝ) + ε) * n)
    have hh := (div_lt_iff₀ hε).mp hn'
    apply Nat.cast_lt (α := ℝ) |>.mp; rw [Nat.cast_add]; dsimp [g,d,r] at *; linarith
  have h := channel_error_le C hn0 p hr (by dsimp [r]; linarith) hdn hgap hd' c hc
  have hlog : 0 ≤ log (b : ℝ) := log_nonneg (by exact_mod_cast NeZero.pos b)
  have hterm : (2 : ℝ)^n / (b : ℝ)^g ≤ exp (-a * n) := by
    have hp : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul, ← exp_log hp, ← exp_nat_mul,
      ← exp_sub]
    apply exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (ε / 4 * n)) hlog
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (2 * (r - p)^2) (ε / 4 * log b - log 2)) hnR
    dsimp [a,g]; linarith only [h1,h2]
  have htail : exp (-2 * n * (r - p)^2) ≤ exp (-a * n) := by
    apply exp_le_exp.mpr; nlinarith only [mul_le_mul_of_nonneg_right (min_le_left .. : a ≤ _) hnR]
  exact h.trans ((add_le_add htail hterm).trans_eq (by ring))

end MathlibExt.InformationTheory.LargeAlphabetNoiseIsolation
