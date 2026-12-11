/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Probability of recovering a polynomial model

Evaluation, selected monomial spans, optimality, interpolation, and recovery rates for
finite-field data, with the recovery probability formula and its asymptotic limits.

Sources: Edgar Delgado-Eckert, "Reverse Engineering Time Discrete Finite Dynamical Systems:
A Feasible Undertaking?", PLoS ONE 4 (2009), e4939,
https://doi.org/10.1371/journal.pone.0004939; preprint (2007), Section 3,
https://doi.org/10.48550/arXiv.0706.3234.
-/

@[expose] public section

namespace WantedExt.Biology.PolynomialModelRecoveryWanted

open scoped BigOperators
open Filter

/-- Evaluation at the observed points. -/
def evaluationMap (K A : Type*) [Field K] {m : ℕ} (X : Fin m → A) :
    (A → K) →ₗ[K] (Fin m → K) where
  toFun f i := f (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The span of the chosen basis vectors. -/
noncomputable def selectedSpan {K A ι : Type*} [Field K]
    (b : Module.Basis ι K (A → K)) (S : Finset ι) : Submodule K (A → K) :=
  Submodule.span K (b '' (S : Set ι))

/-- Optimality: every selection of `m` basis vectors complements the evaluation kernel.
This is the direct-sum formulation of general position. -/
def IsOptimal {K A ι : Type*} [Field K] {m : ℕ}
    (b : Module.Basis ι K (A → K)) (X : Fin m → A) : Prop :=
  ∀ S : Finset ι, S.card = m →
    IsCompl (selectedSpan b S) (evaluationMap K A X).ker

/-- The interpolant in the selected span, obtained by projecting along the evaluation kernel. -/
noncomputable def interpolant {K A ι : Type*} [Field K] {m : ℕ}
    (b : Module.Basis ι K (A → K)) (X : Fin m → A) (hopt : IsOptimal b X)
    (S : {S : Finset ι // S.card = m}) (f : A → K) : A → K :=
  ((selectedSpan b S.val).projectionOnto (evaluationMap K A X).ker
    (hopt S.val S.property) f : A → K)

/-- Probability of actual recovery under the uniform law on the finite space of `m`-element
basis selections: the cardinality of the recovery event divided by that of the sample space.
The theorem below ensures that this space is nonempty. -/
noncomputable def recoveryProbability {K A ι : Type*} [Field K] [Fintype ι] {m : ℕ}
    (b : Module.Basis ι K (A → K)) (X : Fin m → A) (hopt : IsOptimal b X)
    (f : A → K) : ℝ := by
  classical
  exact (Fintype.card {S : {S : Finset ι // S.card = m} //
    interpolant b X hopt S f = f} : ℝ) /
    (Fintype.card {S : Finset ι // S.card = m} : ℝ)

/-- For natural numbers `d`, `m`, `t`, the recovery rate is
`C(d - t, d - m) / C(d, m)` if `t ≤ m`, and `0` otherwise.
Subtraction is truncated at `0`; the real quotient is `0` when `C(d, m) = 0`.
With `d = q^n`, this is Delgado-Eckert's (2009) formula, Theorem 17. -/
noncomputable def recoveryRate (d m t : ℕ) : ℝ :=
  if t ≤ m then ((d - t).choose (d - m) : ℝ) / (d.choose m : ℝ) else 0

private theorem interpolant_properties {K A ι : Type*} [Field K] {m : ℕ}
    (b : Module.Basis ι K (A → K)) (X : Fin m → A) (hopt : IsOptimal b X)
    (S : {S : Finset ι // S.card = m}) (f : A → K) :
    interpolant b X hopt S f ∈ selectedSpan b S.val ∧
    evaluationMap K A X (interpolant b X hopt S f) = evaluationMap K A X f ∧
    (∀ g : A → K, g ∈ selectedSpan b S.val →
      evaluationMap K A X g = evaluationMap K A X f →
      g = interpolant b X hopt S f) ∧
    (interpolant b X hopt S f = f ↔ (b.repr f).support ⊆ S.val) := by
  classical
  let p := selectedSpan b S.val
  let e := evaluationMap K A X
  have hc : IsCompl p e.ker := hopt S.val S.property
  have hmem : interpolant b X hopt S f ∈ p :=
    (p.projectionOnto e.ker hc f).property
  have hsub : f - interpolant b X hopt S f ∈ e.ker :=
    p.sub_projection_mem hc f
  have heval : e (interpolant b X hopt S f) = e f := by
    have hz := LinearMap.mem_ker.mp hsub
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  refine ⟨hmem, heval, ?_, ?_⟩
  · intro g hg he
    have hker : g - interpolant b X hopt S f ∈ e.ker := by
      rw [LinearMap.mem_ker, map_sub, he, heval, sub_self]
    have hzero : g - interpolant b X hopt S f = 0 := by
      have hi : g - interpolant b X hopt S f ∈ p ⊓ e.ker :=
        ⟨p.sub_mem hg hmem, hker⟩
      rw [hc.inf_eq_bot] at hi
      exact hi
    exact sub_eq_zero.mp hzero
  · change p.projection e.ker hc f = f ↔ (b.repr f).support ⊆ S.val
    rw [p.projection_eq_self_iff hc f]
    exact b.mem_span_image

private theorem probability_eq_rate {K A ι : Type*} [Field K] [Fintype ι] {m : ℕ}
    (b : Module.Basis ι K (A → K)) (X : Fin m → A) (hopt : IsOptimal b X)
    (f : A → K) (hm : m ≤ Fintype.card ι) :
    recoveryProbability b X hopt f = recoveryRate (Fintype.card ι) m
      (b.repr f).support.card := by
  classical
  let T := (b.repr f).support
  have he : Fintype.card {S : {S : Finset ι // S.card = m} //
      interpolant b X hopt S f = f} =
      Fintype.card {S : Finset ι // S.card = m ∧ T ⊆ S} := by
    apply Fintype.card_congr
    exact
      { toFun := fun S => ⟨S.val.val, S.val.property,
          (interpolant_properties b X hopt S.val f).2.2.2.mp S.property⟩
        invFun := fun S => ⟨⟨S.val, S.property.1⟩,
          (interpolant_properties b X hopt ⟨S.val, S.property.1⟩ f).2.2.2.mpr
            S.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [recoveryProbability, he, Fintype.card_finset_len]
  change _ = recoveryRate (Fintype.card ι) m T.card
  by_cases ht : T.card ≤ m
  · rw [recoveryRate, ite_eq_left ht, Fintype.subtype_card]
    have hfilter : (Finset.univ.filter fun S : Finset ι => S.card = m ∧ T ⊆ S) =
        (Finset.univ.powersetCard m).filter (T ⊆ ·) := by
      ext S
      simp
    rw [hfilter, Finset.card_filter_powersetCard_subset T Finset.univ m
      (Finset.subset_univ _) ht, Finset.card_univ]
    rw [← Nat.choose_symm (Nat.sub_le_sub_right hm T.card)]
    congr 3
    omega
  · have : IsEmpty {S : Finset ι // S.card = m ∧ T ⊆ S} :=
      ⟨fun S => ht (S.property.1 ▸ Finset.card_le_card S.property.2)⟩
    simp [recoveryRate, ht]

private theorem rate_eq_product (d m t : ℕ) (hm : m ≤ d) (ht : t ≤ d) :
    recoveryRate d m t =
      ∏ j ∈ Finset.range t, ((m - j : ℕ) : ℝ) / ((d - j : ℕ) : ℝ) := by
  have hd : (d.choose t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos ht).ne'
  have hdm : (d.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  have hf : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
  have hratio : recoveryRate d m t = (m.choose t : ℝ) / (d.choose t : ℝ) := by
    by_cases htm : t ≤ m
    · have hsym : (d - t).choose (d - m) = (d - t).choose (m - t) := by
        rw [← Nat.choose_symm (Nat.sub_le_sub_right hm t)]
        congr 1
        omega
      have hc : (d.choose m : ℝ) * (m.choose t : ℝ) =
          (d.choose t : ℝ) * ((d - t).choose (m - t) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := d) htm
      rw [recoveryRate, ite_eq_left htm, hsym]
      apply (div_eq_div_iff hdm hd).mpr
      nlinarith [hc]
    · simp [recoveryRate, htm, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge htm)]
  rw [hratio, Finset.prod_div_distrib]
  have hprod (a : ℕ) : (∏ j ∈ Finset.range t, ((a - j : ℕ) : ℝ)) =
      (t.factorial : ℝ) * (a.choose t : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [hprod m, hprod d, mul_div_mul_left _ _ hf]

private theorem rate_le_power (d m t : ℕ) (hm : m ≤ d) (ht : t ≤ d) :
    recoveryRate d m t ≤ ((m : ℝ) / (d : ℝ)) ^ t := by
  have hp : (∏ _j ∈ Finset.range t, (m : ℝ) / d) = ((m : ℝ) / d) ^ t := by
    simp [div_pow]
  rw [rate_eq_product d m t hm ht, ← hp]
  apply Finset.prod_le_prod₀
  · intro j _
    positivity
  · intro j hj
    have hjt := Finset.mem_range.mp hj
    have hjd : j < d := lt_of_lt_of_le hjt ht
    have hden : (0 : ℝ) < ((d - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hjd
    have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.zero_le j).trans_lt hjd
    apply (div_le_div_iff₀ hden hd).mpr
    by_cases hjm : j ≤ m
    · rw [Nat.cast_sub hjm, Nat.cast_sub hjd.le]
      have hmd : (m : ℝ) ≤ d := by exact_mod_cast hm
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hjm)), Nat.cast_zero,
        zero_mul]
      positivity

private theorem rate_tendsto_fraction (q t : ℕ) (hq : 1 < q)
    (M : ℕ → ℕ) (r : ℝ) (hM : ∀ k, M k ≤ q ^ k)
    (hr : Tendsto (fun k => (M k : ℝ) / (q ^ k : ℝ)) atTop (nhds r)) :
    Tendsto (fun k => recoveryRate (q ^ k) (M k) t) atTop (nhds (r ^ t)) := by
  have hqtop : Tendsto (fun k => q ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have hqpos : 0 < q := lt_trans Nat.zero_lt_one hq
  have hrpos : 0 ≤ r := le_of_tendsto_of_tendsto tendsto_const_nhds hr
    (Eventually.of_forall fun _ => by positivity)
  have hsmall (j : ℕ) : Tendsto (fun k => (j : ℝ) / (q ^ k : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).comp hqtop
  have hfactor (j : ℕ) : Tendsto
      (fun k => ((M k - j : ℕ) : ℝ) / ((q ^ k - j : ℕ) : ℝ)) atTop (nhds r) := by
    have hnum : Tendsto (fun k => ((M k - j : ℕ) : ℝ) / (q ^ k : ℝ))
        atTop (nhds r) := by
      have hmax := (hr.sub (hsmall j)).max (tendsto_const_nhds (x := (0 : ℝ)))
      simp only [sub_zero, max_eq_left hrpos] at hmax
      convert hmax using 1
      funext k
      rw [← sub_div, ← zero_div (q ^ k : ℝ), max_div_div_right (by positivity)]
      congr 1
      by_cases hj : j ≤ M k
      · rw [Nat.cast_sub hj, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hj))]
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hj)), Nat.cast_zero,
          max_eq_right (sub_nonpos.mpr (by exact_mod_cast Nat.le_of_not_ge hj))]
    have hden : Tendsto (fun k => ((q ^ k - j : ℕ) : ℝ) / (q ^ k : ℝ))
        atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsmall j)
      simp only [sub_zero] at h
      apply h.congr'
      filter_upwards [hqtop.eventually (eventually_ge_atTop j)] with k hk
      rw [Nat.cast_sub hk, Nat.cast_pow, sub_div, div_self (by positivity)]
    have h := hnum.div hden one_ne_zero
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [] with k
    change (_ / (q ^ k : ℝ)) / (_ / (q ^ k : ℝ)) = _
    exact div_div_div_cancel_right₀ (by positivity : (q ^ k : ℝ) ≠ 0) _ _
  have hp := tendsto_finsetProd (Finset.range t) (fun j _ => hfactor j)
  simp only [Finset.prod_const, Finset.card_range] at hp
  apply hp.congr'
  filter_upwards [hqtop.eventually (eventually_ge_atTop t)] with k hk
  exact (rate_eq_product (q ^ k) (M k) t (hM k) hk).symm

private theorem rate_tendsto_zero (q m t : ℕ) (hq : 1 < q) (ht : 0 < t) :
    Tendsto (fun k => recoveryRate (q ^ k) m t) atTop (nhds 0) := by
  have hqtop : Tendsto (fun k => q ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have hmin : ∀ k, min m (q ^ k) ≤ q ^ k := fun _ => min_le_right _ _
  have hlim : Tendsto (fun k => ((min m (q ^ k) : ℕ) : ℝ) / (q ^ k : ℝ))
      atTop (nhds 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).comp hqtop
    apply h.congr'
    filter_upwards [hqtop.eventually (eventually_ge_atTop m)] with k hk
    simp [min_eq_left hk, Nat.cast_pow]
  have h := rate_tendsto_fraction q t hq (fun k => min m (q ^ k)) 0 hmin hlim
  rw [zero_pow ht.ne'] at h
  apply h.congr'
  filter_upwards [hqtop.eventually (eventually_ge_atTop m)] with k hk
  rw [min_eq_left hk]

/-- **Probability of recovering a polynomial model from optimal finite-field data.**
For a finite field `K` with `q` elements and `n` variables, `b` is the fundamental monomial
basis indexed by exponents below `q`. The `m < q^n` distinct observations are optimal when
every `m`-element monomial selection complements the evaluation kernel. For a nonzero
function `f` with exactly `t` nonzero coefficients in `b`, projection onto a uniformly
chosen monomial span recovers `f` exactly when that selection contains its coefficient
support. The probability is `C(q^n - t, q^n - m) / C(q^n, m)` for `t ≤ m`, and zero otherwise.
For `t ≤ m` it equals the product of `(m - j)/(q^n - j)` over `j < t`, bounded by
`(m/q^n)^t`; for one term it equals `m/q^n`.

For fixed positive `t`, the rate tends to `r^t` along any sequence of integer sample sizes
`M k ≤ q^k` whose observed fractions tend to `r`. This makes precise the fixed-fraction
limit, without requiring `r*q^k` to be integral. For fixed `m` it tends to zero.
The limits concern the same combinatorial rate identified with the recovery probability;
they apply whenever optimal data with those sample sizes exist. The finite-field hypothesis
ensures `q > 1`. The complement formulation is a direct-sum complement of submodules, the
direct-sum formulation of general position, rather than an orthogonal complement for a
positive-definite real or complex inner product.

The source states the fixed-fraction approximation for `r = m/q^n` with `0 < r < 1`,
as `C(d - t, d - rd) / C(d, rd) ≈ r^t` for large `d` (journal Remark 19;
preprint Remark 21). The source does not prove the bound `(m/q^n)^t`, the value
`m/q^n` for one term, or the limit along sequences of sample sizes.

Sources: Edgar Delgado-Eckert, "Reverse Engineering Time Discrete Finite Dynamical Systems:
A Feasible Undertaking?", PLoS ONE 4 (2009), e4939,
https://doi.org/10.1371/journal.pone.0004939; preprint (2007), Section 3,
https://doi.org/10.48550/arXiv.0706.3234. -/
public theorem probability_recovering_polynomial_model
    (K : Type*) [Field K] [Fintype K] (n m t : ℕ)
    (b : Module.Basis (Fin n → Fin (Fintype.card K)) K ((Fin n → K) → K))
    (hb : ∀ (α : Fin n → Fin (Fintype.card K)) (x : Fin n → K),
      b α x = ∏ i : Fin n, x i ^ (α i).val)
    (X : Fin m → (Fin n → K)) (hX : Function.Injective X)
    (hm : m < Fintype.card K ^ n) (hopt : IsOptimal b X)
    (f : (Fin n → K) → K) (hf : f ≠ 0) (ht : (b.repr f).support.card = t) :
    let q := Fintype.card K
    let d := q ^ n
    let P := recoveryProbability b X hopt f
    1 < q ∧
    Module.finrank K ((Fin n → K) → K) = d ∧
    Function.Surjective (evaluationMap K (Fin n → K) X) ∧
    Module.finrank K (evaluationMap K (Fin n → K) X).ker = d - m ∧
    0 < t ∧
    Fintype.card {S : Finset (Fin n → Fin q) // S.card = m} = d.choose m ∧
    0 < Fintype.card {S : Finset (Fin n → Fin q) // S.card = m} ∧
    (∀ S : {S : Finset (Fin n → Fin q) // S.card = m},
      interpolant b X hopt S f ∈ selectedSpan b S.val ∧
      evaluationMap K (Fin n → K) X (interpolant b X hopt S f) =
        evaluationMap K (Fin n → K) X f ∧
      (∀ g : (Fin n → K) → K, g ∈ selectedSpan b S.val →
        evaluationMap K (Fin n → K) X g = evaluationMap K (Fin n → K) X f →
        g = interpolant b X hopt S f) ∧
      (interpolant b X hopt S f = f ↔ (b.repr f).support ⊆ S.val) ∧
      (interpolant b X hopt S f = f → t ≤ m)) ∧
    0 ≤ P ∧ P ≤ 1 ∧
    P = recoveryRate d m t ∧
    (t ≤ m → P = ((d - t).choose (d - m) : ℝ) / (d.choose m : ℝ)) ∧
    (m < t → P = 0) ∧
    (t ≤ m →
      P = ∏ j ∈ Finset.range t, ((m - j : ℕ) : ℝ) / ((d - j : ℕ) : ℝ)) ∧
    (t ≤ m → P ≤ ((m : ℝ) / (d : ℝ)) ^ t) ∧
    (t = 1 → P = (m : ℝ) / (d : ℝ)) ∧
    (∀ (M : ℕ → ℕ) (r : ℝ), (∀ k, M k ≤ q ^ k) →
      Tendsto (fun k => (M k : ℝ) / (q ^ k : ℝ)) atTop (nhds r) →
      Tendsto (fun k => recoveryRate (q ^ k) (M k) t) atTop (nhds (r ^ t))) ∧
    Tendsto (fun k => recoveryRate (q ^ k) m t) atTop (nhds 0) := by
  classical
  dsimp only
  let q := Fintype.card K
  let d := q ^ n
  let P := recoveryProbability b X hopt f
  have hq : 1 < q := by
    apply Fintype.one_lt_card_iff.mpr
    refine ⟨b (fun _ => 0) (fun _ => 0), 0, ?_⟩
    rw [hb]
    simp
  have hcard : Fintype.card (Fin n → Fin q) = d := by simp [d]
  have hfin : Module.finrank K ((Fin n → K) → K) = d :=
    (Module.finrank_eq_card_basis b).trans hcard
  have heval : Function.Surjective (evaluationMap K (Fin n → K) X) :=
    hX.surjective_comp_right
  have hker : Module.finrank K (evaluationMap K (Fin n → K) X).ker = d - m := by
    have h := (evaluationMap K (Fin n → K) X).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr heval, finrank_top, Module.finrank_pi,
      Fintype.card_fin, hfin] at h
    omega
  have htpos : 0 < t := by
    rw [← ht, Finset.card_pos, Finsupp.support_nonempty_iff]
    intro h
    apply hf
    apply b.repr.injective
    simpa using h
  have htd : t ≤ d := by
    rw [← ht, ← hcard]
    exact Finset.card_le_univ _
  have hcardS : Fintype.card {S : Finset (Fin n → Fin q) // S.card = m} =
      d.choose m := by rw [Fintype.card_finset_len, hcard]
  have hposS : 0 < Fintype.card {S : Finset (Fin n → Fin q) // S.card = m} := by
    rw [hcardS]
    exact Nat.choose_pos hm.le
  have hinterp : ∀ S : {S : Finset (Fin n → Fin q) // S.card = m},
      interpolant b X hopt S f ∈ selectedSpan b S.val ∧
      evaluationMap K (Fin n → K) X (interpolant b X hopt S f) =
        evaluationMap K (Fin n → K) X f ∧
      (∀ g : (Fin n → K) → K, g ∈ selectedSpan b S.val →
        evaluationMap K (Fin n → K) X g = evaluationMap K (Fin n → K) X f →
        g = interpolant b X hopt S f) ∧
      (interpolant b X hopt S f = f ↔ (b.repr f).support ⊆ S.val) ∧
      (interpolant b X hopt S f = f → t ≤ m) := by
    intro S
    obtain ⟨hmem, he, hu, hr⟩ := interpolant_properties b X hopt S f
    refine ⟨hmem, he, hu, hr, ?_⟩
    intro h
    rw [← ht, ← S.property]
    exact Finset.card_le_card (hr.mp h)
  have hPnonneg : 0 ≤ P := by unfold P recoveryProbability; positivity
  have hPrate : recoveryProbability b X hopt f = recoveryRate d m t := by
    have hmi : m ≤ Fintype.card (Fin n → Fin q) := by rw [hcard]; exact hm.le
    have h := probability_eq_rate b X hopt f hmi
    change P = recoveryRate (Fintype.card (Fin n → Fin q)) m
      (b.repr f).support.card at h
    rwa [hcard, ht] at h
  have hPle : P ≤ 1 := by
    change recoveryProbability b X hopt f ≤ 1
    rw [hPrate]
    apply le_trans (rate_le_power d m t hm.le htd)
    apply pow_le_one₀ (by positivity)
    apply (div_le_one (by exact_mod_cast (Nat.zero_le m).trans_lt hm)).mpr
    exact_mod_cast hm.le
  refine ⟨hq, hfin, heval, hker, htpos, hcardS, hposS, hinterp, hPnonneg, hPle,
    hPrate, ?_, ?_, ?_, ?_, ?_, ?_, rate_tendsto_zero q m t hq htpos⟩
  · intro htm
    rw [hPrate, recoveryRate, ite_eq_left htm]
  · intro hmt
    simp [hPrate, recoveryRate, Nat.not_le_of_gt hmt]
  · intro _
    exact hPrate.trans (rate_eq_product d m t hm.le htd)
  · intro _
    rw [hPrate]
    exact rate_le_power d m t hm.le htd
  · intro htone
    rw [hPrate, rate_eq_product d m t hm.le htd, htone]
    simp [d, q]
  · intro M r hM hr
    exact rate_tendsto_fraction q t hq M r hM hr

end WantedExt.Biology.PolynomialModelRecoveryWanted
