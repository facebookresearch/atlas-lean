/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.GroupTheory.SpecificGroups.Cyclic


/-!
# Half-good thresholds for products of prime-power cyclic groups

We bound the probability of bad independently sampled sequences by counting sign choices
and elements of small order, and deduce the logarithmic-exponential upper bound.

## References

* Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in Abelian
  Groups*, INTEGERS 24 (2024), Article A93, Theorem 4.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Half-good threshold.** For a finite abelian group $\Gamma$, $P_{1/2}(\Gamma)$ is the least
$t \ge 0$ such that a uniformly random sequence of $t$ elements of $\Gamma$ is good (has a
nonempty zero-sum subsequence with cross number at most one) with probability at least $1/2$,
that is, such that at least half of the $|\Gamma|^t$ sequences of length $t$ are good. If no
such $t$ exists, $P_{1/2}(\Gamma)$ is defined to be $0$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, Section 1.1 (definition of `P_{1/2}(Γ)`). -/
noncomputable def halfGoodThreshold (Γ : Type*) [AddCommGroup Γ] [Finite Γ] : ℕ :=
  sInf {t : ℕ | (1 : ℝ) / 2 ≤ goodSequenceProb Γ t}

open Finset
open scoped symmDiff
open Classical in
private theorem bad_large_count (G : Type*) [AddCommGroup G] [Fintype G]
    (s : ℕ) (hs : 0 < s) :
    2 ^ s * (univ.filter fun g : Fin s → G =>
      (∀ i, s ≤ addOrderOf (g i)) ∧ ¬IsGoodSequence g).card ≤
        Fintype.card G ^ (s + 1) := by
  classical
  let B := {g : Fin s → G // (∀ i, s ≤ addOrderOf (g i)) ∧ ¬IsGoodSequence g}
  let enc (x : B × Finset (Fin s)) : (Fin s → G) × G :=
    (fun i => if i ∈ x.2 then -x.1.val i else x.1.val i,
      ∑ i ∈ x.2, -x.1.val i)
  have hinj : Function.Injective enc := by
    rintro ⟨g, a⟩ ⟨f, b⟩ heq
    have he : (fun i => if i ∈ a then -g.val i else g.val i) =
        (fun i => if i ∈ b then -f.val i else f.val i) := congrArg Prod.fst heq
    let h : Fin s → G := fun i => if i ∈ a then -g.val i else g.val i
    have ha : ∑ i ∈ a, h i = ∑ i ∈ a, -g.val i := by
      apply sum_congr rfl
      intro i hi
      simp only [h, ite_eq_left hi]
    have hb : ∑ i ∈ b, h i = ∑ i ∈ b, -f.val i := by
      rw [show h = (fun i => if i ∈ b then -f.val i else f.val i) from he]
      apply sum_congr rfl
      intro i hi
      simp only [ite_eq_left hi]
    have hsum : ∑ i ∈ a, h i = ∑ i ∈ b, h i :=
      ha.trans ((congrArg Prod.snd heq).trans hb.symm)
    have hab : a = b := by
      by_contra hne
      have hnonempty : (a ∆ b).Nonempty := symmDiff_nonempty.mpr hne
      have hz : ∑ i ∈ a ∆ b, g.val i = 0 := by
        rw [symmDiff_def, sum_union disjoint_sdiff_sdiff]
        have hleft : ∑ i ∈ a \ b, g.val i = -(∑ i ∈ a \ b, h i) := by
          rw [← sum_neg_distrib]
          apply sum_congr rfl
          intro i hi
          simp only [h, ite_eq_left (mem_sdiff.mp hi).1, neg_neg]
        have hright : ∑ i ∈ b \ a, g.val i = ∑ i ∈ b \ a, h i := by
          apply sum_congr rfl
          intro i hi
          simp only [h, ite_eq_right (mem_sdiff.mp hi).2]
        rw [hleft, hright, neg_add_eq_sub, sum_sdiff_sub_sum_sdiff, hsum, sub_self]
      have hcost : ∑ i ∈ a ∆ b, (1 : ℚ) / addOrderOf (g.val i) ≤ 1 := by
        have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
        calc
          _ ≤ ∑ _i ∈ a ∆ b, (1 : ℚ) / s := by
            apply sum_le_sum
            intro i _
            apply one_div_le_one_div_of_le hsQ
            exact_mod_cast g.property.1 i
          _ = ((a ∆ b).card : ℚ) / s := by simp [div_eq_mul_inv]
          _ ≤ 1 := (div_le_one hsQ).mpr (by exact_mod_cast card_finset_fin_le (a ∆ b))
      exact g.property.2 ⟨a ∆ b, hnonempty, hz, hcost⟩
    subst b
    have hgf : g = f := by
      apply Subtype.ext
      funext i
      have hi := congrFun he i
      by_cases hi' : i ∈ a <;> simpa [hi'] using hi
    subst f
    rfl
  have hc := Fintype.card_le_of_injective enc hinj
  simpa only [B, Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_finset, pow_succ, mul_comm] using hc

open Classical in
private theorem half_le_prob (G : Type*) [AddCommGroup G] [Fintype G]
    (s : ℕ) (hs : 0 < s)
    (hsmall : 4 * s * (univ.filter fun x : G => ¬s ≤ addOrderOf x).card ≤ Fintype.card G)
    (hsigns : 4 * Fintype.card G ≤ 2 ^ s) :
    (1 : ℝ) / 2 ≤ goodSequenceProb G s := by
  classical
  let H := {x : G // s ≤ addOrderOf x}
  let n : ℝ := Fintype.card G
  let l : ℝ := (univ.filter fun x : G => ¬s ≤ addOrderOf x).card
  let good := univ.filter (IsGoodSequence (Γ := G) (t := s))
  let large := univ.filter fun g : Fin s → G => ∀ i, s ≤ addOrderOf (g i)
  let bad := univ.filter fun g : Fin s → G =>
    (∀ i, s ≤ addOrderOf (g i)) ∧ ¬IsGoodSequence g
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hsum : (Fintype.card H : ℝ) + l = n := by
    simp only [H, l, n, Fintype.card_subtype, ← Nat.cast_add,
      card_filter_add_card_filter_not, card_univ]
  have hhigh : Fintype.card H ^ s = large.card := by
    have hc := Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin s => G)
      (p := fun _ x => s ≤ addOrderOf x))
    simpa [H, large, Fintype.card_subtype] using hc.symm
  have hcount : large.card ≤ good.card + bad.card := by
    have h := card_filter_add_card_filter_not (s := large) (IsGoodSequence (Γ := G) (t := s))
    have hb : large.filter (fun g => ¬IsGoodSequence g) = bad := by
      ext g
      simp [large, bad]
    rw [hb] at h
    rw [← h]
    gcongr
    exact filter_subset_filter _ (filter_subset _ _)
  have hbad : (bad.card : ℝ) / n ^ s ≤ 1 / 4 := by
    have hb := bad_large_count G s hs
    have hbR : (2 : ℝ) ^ s * bad.card ≤ n ^ (s + 1) := by
      dsimp [n, bad]
      exact_mod_cast hb
    have hsignR : 4 * n ≤ (2 : ℝ) ^ s := by
      dsimp [n]
      exact_mod_cast hsigns
    rw [div_le_iff₀ (pow_pos hn _), pow_succ] at *
    nlinarith [mul_nonneg (show 0 ≤ (bad.card : ℝ) by positivity)
      (sub_nonneg.mpr hsignR)]
  have hhighprob : (3 : ℝ) / 4 ≤ (Fintype.card H : ℝ) ^ s / n ^ s := by
    have hsmallR : 4 * s * l ≤ n := by
      dsimp [n, l]
      exact_mod_cast hsmall
    have hratio : 1 + -(l / n) = (Fintype.card H : ℝ) / n := by
      apply (eq_div_iff hn.ne').mpr
      field_simp
      linarith
    have hbase : (-2 : ℝ) ≤ -(l / n) := by
      rw [← neg_div, le_div_iff₀ hn]
      have hh : (0 : ℝ) ≤ Fintype.card H := by positivity
      linarith
    have hber := one_add_mul_le_pow (a := -(l / n)) hbase s
    rw [hratio, div_pow] at hber
    apply le_trans _ hber
    rw [mul_neg, ← mul_div_assoc, ← sub_eq_add_neg]
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hn]
    linarith
  have hcountR : (Fintype.card H : ℝ) ^ s ≤ (good.card : ℝ) + bad.card := by
    exact_mod_cast hhigh.trans_le hcount
  have hprob : goodSequenceProb G s = (good.card : ℝ) / n ^ s := by
    simp [goodSequenceProb, n, good, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [hprob]
  have := (div_le_div_of_nonneg_right hcountR (pow_pos hn s).le)
  rw [add_div] at this
  linarith

open Classical in
private theorem small_order_pi_bound (d : ℕ) (q : Fin d → ℕ) [∀ i, NeZero (q i)]
    (s : ℕ) :
    (univ.filter fun x : (i : Fin d) → ZMod (q i) => ¬s ≤ addOrderOf x).card ≤ s ^ (d + 1) := by
  classical
  let G := (i : Fin d) → ZMod (q i)
  let B := {x : G // ¬s ≤ addOrderOf x}
  let K (m : Fin s) := {x : G // (m.val + 1) • x = 0}
  let enc (x : B) : (m : Fin s) × K m :=
    ⟨⟨addOrderOf x.val - 1, by
      have hpos := addOrderOf_pos x.val
      have hlt := lt_of_not_ge x.property
      omega⟩, ⟨x.val, by
        change (addOrderOf x.val - 1 + 1) • x.val = 0
        rw [Nat.sub_add_cancel (addOrderOf_pos x.val), addOrderOf_nsmul_eq_zero]⟩⟩
  have hinj : Function.Injective enc := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : (m : Fin s) × K m => z.2.val) h)
  have hk (m : Fin s) : Fintype.card (K m) ≤ s ^ d := by
    have hc : Fintype.card (K m) =
        ∏ i, Fintype.card {x : ZMod (q i) // (m.val + 1) • x = 0} := by
      calc
        _ = Fintype.card {x : G // ∀ i, (m.val + 1) • x i = 0} :=
          Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by
            change ((fun i => (m.val + 1) • x i) = fun _ => 0) ↔ _
            exact funext_iff))
        _ = Fintype.card ((i : Fin d) → {x : ZMod (q i) // (m.val + 1) • x = 0}) :=
          Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun i => ZMod (q i))
            (p := fun _ x => (m.val + 1) • x = 0))
        _ = _ := Fintype.card_pi
    rw [hc]
    calc
      _ ≤ ∏ _i : Fin d, s := by
        apply prod_le_prod
        intro i _
        rw [Fintype.card_subtype]
        exact (IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod (q i))
          (Nat.succ_pos m.val)).trans (Nat.succ_le_of_lt m.isLt)
      _ = _ := by simp
  have hc := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_sigma] at hc
  have : Fintype.card B ≤ ∑ _m : Fin s, s ^ d :=
    hc.trans (sum_le_sum (fun m _ => hk m))
  simpa [B, Fintype.card_subtype, pow_succ, mul_comm] using this

private theorem half_threshold_linear (d : ℕ) (p : Fin d → ℕ)
    [∀ i, Fact (p i).Prime] (hd : 0 < d) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ k : ℕ in Filter.atTop,
      halfGoodThreshold ((i : Fin d) → ZMod (p i ^ k)) ≤ A * k := by
  classical
  let P := ∏ i, p i
  let A := P + 2
  have hP : 2 ≤ P := by
    calc
      2 ≤ 2 ^ d := Nat.le_self_pow hd.ne' _
      _ = ∏ _i : Fin d, 2 := by simp
      _ ≤ P := prod_le_prod (fun i _ => (Fact.out : (p i).Prime).two_le)
  have hA : 0 < A := by dsimp [A]; omega
  have hsign : 4 * P ≤ 2 ^ A := by
    dsimp [A]
    rw [pow_add]
    have hlt : P < 2 ^ P := Nat.lt_two_pow_self
    norm_num
    omega
  have ho := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (d + 2)
    (by norm_num : (1 : ℝ) < 2)).const_mul_left (4 * (A : ℝ) ^ (d + 2))
  refine ⟨A, hA, ?_⟩
  filter_upwards [ho.def (by norm_num : (0 : ℝ) < 1), Filter.eventually_ge_atTop 1]
    with k hg hk
  have hpoly : 4 * (A * k) ^ (d + 2) ≤ 2 ^ k := by
    have hreal : (4 : ℝ) * ((A : ℝ) * k) ^ (d + 2) ≤ (2 : ℝ) ^ k := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_mul] at hg
      simpa [mul_pow, mul_assoc] using hg
    exact_mod_cast hreal
  have : ∀ i, NeZero (p i ^ k) := fun i =>
    ⟨pow_ne_zero _ (Fact.out : (p i).Prime).ne_zero⟩
  let G := (i : Fin d) → ZMod (p i ^ k)
  have hcard : Fintype.card G = P ^ k := by
    simp [G, Fintype.card_pi, ZMod.card, P, prod_pow]
  have hprob : (1 : ℝ) / 2 ≤ goodSequenceProb G (A * k) := by
    apply half_le_prob G (A * k) (Nat.mul_pos hA (by omega))
    · calc
        _ ≤ 4 * (A * k) * (A * k) ^ (d + 1) :=
          Nat.mul_le_mul_left _ (small_order_pi_bound d (fun i => p i ^ k) (A * k))
        _ = 4 * (A * k) ^ (d + 2) := by simp only [pow_succ]; ring
        _ ≤ 2 ^ k := hpoly
        _ ≤ Fintype.card G := by rw [hcard]; exact Nat.pow_le_pow_left hP k
    · rw [hcard]
      calc
        4 * P ^ k ≤ 4 ^ k * P ^ k := by
          gcongr
          exact Nat.le_self_pow (by omega) _
        _ = (4 * P) ^ k := (mul_pow _ _ _).symm
        _ ≤ (2 ^ A) ^ k := Nat.pow_le_pow_left hsign k
        _ = 2 ^ (A * k) := (pow_mul _ _ _).symm
  exact Nat.sInf_le hprob

/-- **Threshold version of Geroldinger's theorem.** Let $d \ge 0$, let $p_1, \dots, p_d$ be
primes, not necessarily distinct, and for each $k$ let
$\Gamma_k = \prod_{i=1}^d \mathbb{Z}/p_i^k\mathbb{Z}$, and let $P_{1/2}(\Gamma_k)$ be its
half-good threshold. Write $\lg = \log_2$. Then there is a real constant $C$ such that for all
sufficiently large $k$,

$$
P_{1/2}(\Gamma_k) \le k^d \exp\left(\left(\frac{(d+1)! \prod_{i=1}^d \lg p_i}{2}
\lg k\right)^{1/(d+1)} - \frac{d}{d+1} \lg \lg k + C\right).
$$

This is an upper bound only, as in the journal record (the source's final comments say the bound
need not be an equality). The case $d = 0$, where $\Gamma_k$ is trivial, is included.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, Theorem 4 (`integers-2024-A93-thm-4`). -/
public theorem halfGoodThreshold_pi_zmod_prime_pow_le (d : ℕ) (p : Fin d → ℕ)
    [∀ i, Fact (p i).Prime] :
    ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop,
      (halfGoodThreshold ((i : Fin d) → ZMod (p i ^ k)) : ℝ) ≤
        (k : ℝ) ^ d * Real.exp ((((d + 1).factorial : ℝ) * (∏ i, Real.logb 2 (p i)) / 2 *
            Real.logb 2 k) ^ ((1 : ℝ) / (d + 1)) -
          (d : ℝ) / (d + 1) * Real.logb 2 (Real.logb 2 k) + C)
    := by
  classical
  by_cases hd : d = 0
  · subst d
    refine ⟨0, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    let G := (i : Fin 0) → ZMod (p i ^ k)
    have hgood : {g : Fin 1 → G | IsGoodSequence g} = Set.univ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hg : g 0 = 0 := Subsingleton.elim _ _
      exact ⟨{0}, singleton_nonempty _, by simp [hg], by simp [hg]⟩
    have hprob : goodSequenceProb G 1 = 1 := by
      simp [goodSequenceProb, hgood]
    have ht : halfGoodThreshold G ≤ 1 := Nat.sInf_le (by
      change (1 : ℝ) / 2 ≤ goodSequenceProb G 1
      rw [hprob]
      norm_num)
    have hlog : 0 ≤ Real.logb 2 (k : ℝ) := by
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast hk
    have he : 1 ≤ Real.exp (Real.logb 2 k / 2) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have htR : (halfGoodThreshold G : ℝ) ≤ 1 := by exact_mod_cast ht
    simpa [G, div_eq_mul_inv, mul_comm] using htR.trans he
  obtain ⟨A, hA, hbound⟩ := half_threshold_linear d p (Nat.pos_of_ne_zero hd)
  let a : ℝ := ((d + 1).factorial : ℝ) * (∏ i, Real.logb 2 (p i)) / 2
  let r : ℝ := 1 / (d + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos hb
  have hp (i : Fin d) : 0 < Real.logb 2 (p i) :=
    Real.logb_pos hb (by exact_mod_cast (Fact.out : (p i).Prime).one_lt)
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (mul_pos (by exact_mod_cast Nat.factorial_pos (d + 1))
      (prod_pos (fun i _ => hp i))) (by norm_num)
  have har : 0 < a ^ r := Real.rpow_pos_of_pos ha r
  have htop := (Real.tendsto_logb_atTop hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo := (isLittleO_log_rpow_atTop hr).comp_tendsto htop
  refine ⟨Real.log A, ?_⟩
  filter_upwards [hbound, hlo.def (mul_pos hlog2 har), htop.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 1] with k hk hg hx hk1
  let x := Real.logb 2 k
  change 1 ≤ x at hx
  have hx0 : 0 ≤ x := by linarith
  have hxp : 0 ≤ x ^ r := Real.rpow_nonneg hx0 r
  change ‖Real.log x‖ ≤ Real.log 2 * a ^ r * ‖x ^ r‖ at hg
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx), Real.norm_eq_abs,
    abs_of_nonneg hxp] at hg
  have hroot : Real.logb 2 x ≤ (a * x) ^ r := by
    rw [Real.logb, div_le_iff₀ hlog2, Real.mul_rpow ha.le hx0]
    nlinarith
  have hc : (d : ℝ) / (d + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  have hxlog : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hexp : (A : ℝ) ≤ Real.exp ((a * x) ^ r -
      (d : ℝ) / (d + 1) * Real.logb 2 x + Real.log A) := by
    calc
      (A : ℝ) = Real.exp (Real.log A) :=
        (Real.exp_log (by exact_mod_cast hA : (0 : ℝ) < A)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hcost := mul_le_mul_of_nonneg_right hc hxlog
        linarith)
  have hkR : (halfGoodThreshold ((i : Fin d) → ZMod (p i ^ k)) : ℝ) ≤ (A : ℝ) * k := by
    exact_mod_cast hk
  have hkd : (k : ℝ) ≤ (k : ℝ) ^ d :=
    le_self_pow₀ (by exact_mod_cast hk1) hd
  apply hkR.trans
  change (A : ℝ) * k ≤ (k : ℝ) ^ d * Real.exp ((a * x) ^ r -
    (d : ℝ) / (d + 1) * Real.logb 2 x + Real.log A)
  calc
    _ = (k : ℝ) * A := mul_comm _ _
    _ ≤ (k : ℝ) ^ d * A := mul_le_mul_of_nonneg_right hkd (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end

end MetaMathlibExt
