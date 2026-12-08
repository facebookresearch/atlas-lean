/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Topology.Germ

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# The ring of convergent power series germs at the origin of `ℂⁿ`

This file introduces the ring `holomorphicGerms n` of germs at `0 ∈ ℂⁿ` of functions that are
analytic at `0`, the local ring usually written `𝒪_{ℂⁿ,0}` or `ℂ{z₁, …, zₙ}`. It is a subring of
Mathlib's ring `Filter.Germ (𝓝 (0 : Fin n → ℂ)) ℂ` of all germs of functions at `0`.

* Evaluation at `0` is a surjective ring homomorphism to `ℂ`; a germ is a unit exactly when its
  value at `0` is nonzero, so `holomorphicGerms n` is a local ring whose maximal ideal consists of
  the germs vanishing at `0`.
* Taking Taylor coefficients gives an injective ring homomorphism
  `holomorphicGerms.taylorMap : holomorphicGerms n →+* MvPowerSeries (Fin n) ℂ`. The coefficient
  of a function `f` at the multi-index `m` of total degree `k` is defined from the `k`-th iterated
  Fréchet derivative of `f` at `0`, summed over all orderings of the coordinate directions
  recorded by `m` and divided by `k!`. Additivity is clear, and multiplicativity follows from the
  one-variable Leibniz rule applied on each complex line through `0`, which shows that the
  homogeneous parts of a product are the Cauchy products of the homogeneous parts.
  Injectivity is the uniqueness of power series expansions, and it makes `holomorphicGerms n`
  an integral domain.

## Main declarations

* `MathlibExt.SeveralComplexVariables.holomorphicGerms`: the ring of convergent germs at `0`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.evalAtZero`: evaluation at `0`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.isUnit_iff_evalAtZero_ne_zero` and the
  `IsLocalRing` instance; `holomorphicGerms.maximalIdeal_eq_ker_evalAtZero`.
* `MathlibExt.SeveralComplexVariables.taylorCoeff` and `taylorSeries`: Taylor coefficients of a
  function at `0` and the resulting formal power series.
* `MathlibExt.SeveralComplexVariables.taylorSeries_mul`: the Taylor series of a product of
  functions analytic at `0` is the product of their Taylor series.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.taylorMap` and
  `holomorphicGerms.taylorMap_injective`: the injective Taylor ring homomorphism into formal
  power series, and the resulting `IsDomain` instance.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Section 6.1.
* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public noncomputable section

open Filter Topology
open scoped Nat

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-! ### The germ ring -/

/-- The ring `𝒪_{ℂⁿ,0}` of convergent power series germs at the origin: the germs at `0` of
functions `ℂⁿ → ℂ` that are analytic at `0`, as a subring of the ring of all germs at `0`. -/
def holomorphicGerms (n : ℕ) : Subring (Germ (𝓝 (0 : Fin n → ℂ)) ℂ) where
  carrier := {g | ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ (f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = g}
  zero_mem' := ⟨0, analyticAt_const, Germ.coe_zero⟩
  one_mem' := ⟨1, analyticAt_const, Germ.coe_one⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, Germ.coe_add f g⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, Germ.coe_mul f g⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, Germ.coe_neg f⟩

theorem mem_holomorphicGerms {g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ} :
    g ∈ holomorphicGerms n ↔
      ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ (f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = g :=
  Iff.rfl

theorem coe_mem_holomorphicGerms {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    (f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) ∈ holomorphicGerms n :=
  ⟨f, hf, rfl⟩

namespace holomorphicGerms

/-- The germ at `0` of a function analytic at `0`, as an element of `holomorphicGerms n`. -/
def ofAnalyticAt (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) : holomorphicGerms n :=
  ⟨f, coe_mem_holomorphicGerms hf⟩

@[simp]
theorem coe_ofAnalyticAt (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    ((ofAnalyticAt f hf : holomorphicGerms n) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = f :=
  rfl

theorem ofAnalyticAt_eq_ofAnalyticAt_iff {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) : ofAnalyticAt f hf = ofAnalyticAt g hg ↔ f =ᶠ[𝓝 0] g := by
  rw [← Subtype.coe_inj, coe_ofAnalyticAt, coe_ofAnalyticAt, Germ.coe_eq]

/-- Every element of `holomorphicGerms n` is the germ of a function analytic at `0`. -/
theorem exists_eq_ofAnalyticAt (g : holomorphicGerms n) :
    ∃ (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0), g = ofAnalyticAt f hf := by
  obtain ⟨f, hf, hfg⟩ := g.2
  exact ⟨f, hf, Subtype.ext hfg.symm⟩

/-- A chosen representative, analytic at `0`, of a convergent germ. Only its germ at `0` is
meaningful. -/
noncomputable def analyticRep (g : holomorphicGerms n) : (Fin n → ℂ) → ℂ :=
  Classical.choose g.2

theorem analyticAt_analyticRep (g : holomorphicGerms n) : AnalyticAt ℂ (analyticRep g) 0 :=
  (Classical.choose_spec g.2).1

@[simp]
theorem coe_analyticRep (g : holomorphicGerms n) :
    (analyticRep g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = g :=
  (Classical.choose_spec g.2).2

@[simp]
theorem ofAnalyticAt_analyticRep (g : holomorphicGerms n) :
    ofAnalyticAt (analyticRep g) (analyticAt_analyticRep g) = g :=
  Subtype.ext (coe_analyticRep g)

theorem analyticRep_ofAnalyticAt (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    analyticRep (ofAnalyticAt f hf) =ᶠ[𝓝 0] f :=
  Germ.coe_eq.1 (coe_analyticRep _)

/-! ### Evaluation at the origin and the local ring structure -/

/-- Evaluation at `0` of a convergent germ. -/
noncomputable def evalAtZero : holomorphicGerms n →+* ℂ :=
  Germ.valueRingHom.comp (holomorphicGerms n).subtype

@[simp]
theorem evalAtZero_ofAnalyticAt (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    evalAtZero (ofAnalyticAt f hf) = f 0 :=
  rfl

theorem evalAtZero_eq_analyticRep (g : holomorphicGerms n) :
    evalAtZero g = analyticRep g 0 := by
  conv_lhs => rw [← ofAnalyticAt_analyticRep g]
  rfl

theorem evalAtZero_surjective : Function.Surjective (evalAtZero (n := n)) :=
  fun c => ⟨ofAnalyticAt (fun _ => c) analyticAt_const, rfl⟩

/-- A convergent germ is a unit if and only if its value at `0` is nonzero. -/
theorem isUnit_iff_evalAtZero_ne_zero (g : holomorphicGerms n) :
    IsUnit g ↔ evalAtZero g ≠ 0 := by
  refine ⟨fun h => isUnit_iff_ne_zero.1 (h.map evalAtZero), fun h0 => ?_⟩
  obtain ⟨f, hf, rfl⟩ := exists_eq_ofAnalyticAt g
  rw [evalAtZero_ofAnalyticAt] at h0
  refine IsUnit.of_mul_eq_one (ofAnalyticAt f⁻¹ (hf.inv h0)) (Subtype.ext ?_)
  change ((f * f⁻¹ : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = ((1 : (Fin n → ℂ) → ℂ) : _)
  refine Germ.coe_eq.2 ?_
  filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
  exact mul_inv_cancel₀ hz

instance : IsLocalRing (holomorphicGerms n) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb hab => ?_
  rw [mem_nonunits_iff, isUnit_iff_evalAtZero_ne_zero, not_not] at ha hb
  rw [isUnit_iff_evalAtZero_ne_zero, map_add, ha, hb, add_zero] at hab
  exact hab rfl

/-- The maximal ideal of `holomorphicGerms n` consists of the germs vanishing at `0`. -/
theorem maximalIdeal_eq_ker_evalAtZero :
    IsLocalRing.maximalIdeal (holomorphicGerms n) = RingHom.ker (evalAtZero (n := n)) := by
  ext g
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_evalAtZero_ne_zero, not_not,
    RingHom.mem_ker]

end holomorphicGerms

/-! ### Taylor coefficients of a function at the origin -/

/-- The multi-index of a tuple of coordinate indices: for `j : Fin k → Fin n`, the `i`-th entry
of `exponentOf j` counts the positions `t` with `j t = i`. -/
noncomputable def exponentOf {k : ℕ} (j : Fin k → Fin n) : Fin n →₀ ℕ :=
  ∑ t, Finsupp.single (j t) 1

/-- The Taylor coefficient at `0` of `f : ℂⁿ → ℂ` at the multi-index `m` of total degree `k`:
the sum of `iteratedFDeriv ℂ k f 0` over all tuples of standard basis vectors whose multi-index
is `m`, divided by `k!`. For a function analytic at `0` this is the coefficient of `zᵐ` in its
power series expansion (`eventually_hasSum_taylorCoeff`). -/
noncomputable def taylorCoeff (f : (Fin n → ℂ) → ℂ) (m : Fin n →₀ ℕ) : ℂ :=
  ((m.degree)! : ℂ)⁻¹ *
    ∑ j ∈ Finset.univ.filter (fun j : Fin m.degree → Fin n => exponentOf j = m),
      iteratedFDeriv ℂ m.degree f 0 fun t => Pi.single (j t) 1

/-- The Taylor series at `0` of `f : ℂⁿ → ℂ`, as a formal power series in `n` variables. -/
noncomputable def taylorSeries (f : (Fin n → ℂ) → ℂ) : MvPowerSeries (Fin n) ℂ :=
  fun m => taylorCoeff f m

@[simp]
theorem coeff_taylorSeries (f : (Fin n → ℂ) → ℂ) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (taylorSeries f) = taylorCoeff f m :=
  rfl

/-- The homogeneous part of degree `k` of the Taylor expansion of `f` at `0`, as a polynomial. -/
noncomputable def taylorHomogeneousPart (f : (Fin n → ℂ) → ℂ) (k : ℕ) :
    MvPolynomial (Fin n) ℂ :=
  ((k)! : ℂ)⁻¹ • ∑ j : Fin k → Fin n,
    MvPolynomial.monomial (exponentOf j) (iteratedFDeriv ℂ k f 0 fun t => Pi.single (j t) 1)

theorem exponentOf_apply {k : ℕ} (j : Fin k → Fin n) (i : Fin n) :
    exponentOf j i = (Finset.univ.filter fun t => j t = i).card := by
  classical
  rw [exponentOf, Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun t _ => by simp [Finsupp.single_apply]

@[simp]
theorem degree_exponentOf {k : ℕ} (j : Fin k → Fin n) : (exponentOf j).degree = k := by
  simp [exponentOf, map_sum]

theorem prod_eq_prod_exponentOf {k : ℕ} (j : Fin k → Fin n) (z : Fin n → ℂ) :
    ∏ t, z (j t) = (exponentOf j).prod fun i v => z i ^ v := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    ← Finset.prod_fiberwise_of_maps_to (g := j) (t := Finset.univ) (fun t _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exponentOf_apply, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]

/-- Expanding every argument of the diagonal value of the iterated derivative in the standard
basis. -/
theorem iteratedFDeriv_apply_diag_eq_sum (f : (Fin n → ℂ) → ℂ) (k : ℕ) (z : Fin n → ℂ) :
    iteratedFDeriv ℂ k f 0 (fun _ => z) =
      ∑ j : Fin k → Fin n, (∏ t, z (j t)) • iteratedFDeriv ℂ k f 0 fun t => Pi.single (j t) 1 := by
  have hz : (fun _ : Fin k => z) = fun _ : Fin k => ∑ i, z i • Pi.single i (1 : ℂ) := by
    funext t
    exact pi_eq_sum_univ' z
  rw [hz, ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun r _ =>
    (iteratedFDeriv ℂ k f 0).map_smul_univ (fun t => z (r t)) fun t => Pi.single (r t) (1 : ℂ)

/-- The diagonal value of the `k`-th iterated derivative at `0` is `k!` times the sum of the
monomials of degree `k`, weighted by the Taylor coefficients. -/
theorem iteratedFDeriv_apply_diag_eq_sum_taylorCoeff (f : (Fin n → ℂ) → ℂ) (k : ℕ)
    (z : Fin n → ℂ) :
    iteratedFDeriv ℂ k f 0 (fun _ => z) =
      (k ! : ℂ) * ∑ m ∈ Finset.univ.image (exponentOf (n := n) (k := k)),
        taylorCoeff f m * m.prod fun i v => z i ^ v := by
  classical
  rw [iteratedFDeriv_apply_diag_eq_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun j : Fin k → Fin n => exponentOf j) (t := Finset.univ.image exponentOf)
    (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨j0, _, rfl⟩ := Finset.mem_image.1 hm
  have hk : (exponentOf j0).degree = k := degree_exponentOf j0
  have hfact : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [taylorCoeff]
  revert hk
  generalize (exponentOf j0).degree = d
  rintro rfl
  rw [mul_assoc, mul_inv_cancel_left₀ hfact, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_eq_mul, prod_eq_prod_exponentOf, (Finset.mem_filter.1 hj).2, mul_comm]

/-- For `f` analytic at `0`, the `k`-th derivative at `0` of the restriction of `f` to the complex
line through `z` is the diagonal value `D^k f(0)(z, …, z)`. -/
theorem iteratedDeriv_comp_smul_eq {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ)
    (z : Fin n → ℂ) :
    iteratedDeriv k (fun t : ℂ => f (t • z)) 0 = iteratedFDeriv ℂ k f 0 fun _ => z := by
  obtain ⟨p, r, hr⟩ := hf
  let L : ℂ →L[ℂ] (Fin n → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have hL0 : L 0 = 0 := by simp [L]
  have hr' : HasFPowerSeriesOnBall f p (L 0) r := by rwa [hL0]
  have hrL : HasFPowerSeriesOnBall (f ∘ L) (p.compContinuousLinearMap L) 0 (r / ‖L‖ₑ) :=
    hr'.compContinuousLinearMap
  have hcomp : (p.compContinuousLinearMap L) k (fun _ => (1 : ℂ)) = p k fun _ => z := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1
    funext
    simp [L]
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hr.factorial_smul z k, ← hcomp, hrL.factorial_smul 1 k]
  rfl

theorem eval_taylorHomogeneousPart (f : (Fin n → ℂ) → ℂ) (k : ℕ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (taylorHomogeneousPart f k) =
      ((k)! : ℂ)⁻¹ * iteratedFDeriv ℂ k f 0 fun _ => z := by
  classical
  simp only [taylorHomogeneousPart, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_sum, MvPolynomial.eval_monomial,
    iteratedFDeriv_apply_diag_eq_sum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [← prod_eq_prod_exponentOf, mul_comm]

theorem coeff_taylorHomogeneousPart (f : (Fin n → ℂ) → ℂ) (k : ℕ) (m : Fin n →₀ ℕ) :
    (taylorHomogeneousPart f k).coeff m = if m.degree = k then taylorCoeff f m else 0 := by
  classical
  have hcoeff : (taylorHomogeneousPart f k).coeff m = ((k)! : ℂ)⁻¹ *
      ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n => exponentOf j = m),
        iteratedFDeriv ℂ k f 0 fun t => Pi.single (j t) 1 := by
    simp only [taylorHomogeneousPart, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, smul_eq_mul, Finset.sum_filter]
  rw [hcoeff]
  split_ifs with h
  · subst h
    rfl
  · rw [Finset.filter_false_of_mem fun j _ (hj : exponentOf j = m) => h (hj ▸ degree_exponentOf j)]
    simp

theorem taylorHomogeneousPart_mul {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    taylorHomogeneousPart (f * g) k =
      ∑ j ∈ Finset.range (k + 1), taylorHomogeneousPart f j * taylorHomogeneousPart g (k - j) := by
  refine MvPolynomial.funext fun z => ?_
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, eval_taylorHomogeneousPart]
  have hslice : ∀ {h : (Fin n → ℂ) → ℂ}, AnalyticAt ℂ h 0 →
      AnalyticAt ℂ (fun t : ℂ => h (t • z)) 0 := fun {h} hh => by
    have hL := ((ContinuousLinearMap.id ℂ ℂ).smulRight z).analyticAt (0 : ℂ)
    have h0 : ((ContinuousLinearMap.id ℂ ℂ).smulRight z) (0 : ℂ) = 0 := by simp
    have := AnalyticAt.comp (g := h) (by rwa [h0]) hL
    simpa [Function.comp_def] using this
  have hfz := hslice hf
  have hgz := hslice hg
  have key : iteratedDeriv k (fun t : ℂ => (f * g) (t • z)) 0 =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
        iteratedDeriv j (fun t : ℂ => f (t • z)) 0 *
          iteratedDeriv (k - j) (fun t : ℂ => g (t • z)) 0 :=
    iteratedDeriv_mul hfz.contDiffAt hgz.contDiffAt
  rw [iteratedDeriv_comp_smul_eq (hf.mul hg)] at key
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [iteratedDeriv_comp_smul_eq hf, iteratedDeriv_comp_smul_eq hg]
  have hfact : (k.choose j : ℂ) * (j ! : ℂ) * ((k - j)! : ℂ) = (k ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h3 : ((k - j)! : ℂ) ≠ 0 := by exact_mod_cast (k - j).factorial_ne_zero
  field_simp
  linear_combination (iteratedFDeriv ℂ j f 0 (fun _ => z) *
    iteratedFDeriv ℂ (k - j) g 0 (fun _ => z)) * hfact

/-- Cauchy product formula for the Taylor coefficients of `f * g`, for `f`, `g` analytic at `0`. -/
theorem taylorCoeff_mul {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (m : Fin n →₀ ℕ) :
    taylorCoeff (f * g) m =
      ∑ p ∈ Finset.antidiagonal m, taylorCoeff f p.1 * taylorCoeff g p.2 := by
  classical
  have hlhs : (taylorHomogeneousPart (f * g) m.degree).coeff m = taylorCoeff (f * g) m := by
    rw [coeff_taylorHomogeneousPart, ite_eq_left rfl]
  rw [← hlhs, taylorHomogeneousPart_mul hf hg, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hdeg : p.1.degree + p.2.degree = m.degree := by
    rw [← map_add, Finset.mem_antidiagonal.1 hp]
  rw [Finset.sum_eq_single p.1.degree]
  · rw [coeff_taylorHomogeneousPart, coeff_taylorHomogeneousPart, ite_eq_left rfl,
      ite_eq_left (by omega)]
  · intro j _ hj
    rw [coeff_taylorHomogeneousPart, ite_eq_right (Ne.symm hj), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem taylorCoeff_add {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (m : Fin n →₀ ℕ) : taylorCoeff (f + g) m = taylorCoeff f m + taylorCoeff g m := by
  rw [taylorCoeff, taylorCoeff, taylorCoeff, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt]
  rfl

@[simp]
theorem taylorCoeff_zero (f : (Fin n → ℂ) → ℂ) : taylorCoeff f 0 = f 0 := by
  rw [taylorCoeff]
  generalize hd : (0 : Fin n →₀ ℕ).degree = d
  obtain rfl : d = 0 := by rw [← hd]; exact map_zero _
  simp [exponentOf]

theorem taylorCoeff_const (c : ℂ) (m : Fin n →₀ ℕ) :
    taylorCoeff (fun _ : Fin n → ℂ => c) m = if m = 0 then c else 0 := by
  classical
  split_ifs with hm
  · subst hm
    exact taylorCoeff_zero _
  · have hk : m.degree ≠ 0 := fun h => hm ((Finsupp.degree_eq_zero_iff m).1 h)
    rw [taylorCoeff, Finset.sum_eq_zero fun j _ => ?_, mul_zero]
    rw [congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℂ) hk c) 0]
    rfl

theorem taylorCoeff_congr {f g : (Fin n → ℂ) → ℂ} (h : f =ᶠ[𝓝 0] g) (m : Fin n →₀ ℕ) :
    taylorCoeff f m = taylorCoeff g m := by
  rw [taylorCoeff, taylorCoeff, (h.iteratedFDeriv (𝕜 := ℂ) m.degree).self_of_nhds]

theorem taylorSeries_congr {f g : (Fin n → ℂ) → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorSeries f = taylorSeries g :=
  funext (taylorCoeff_congr h)

theorem taylorSeries_add {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) : taylorSeries (f + g) = taylorSeries f + taylorSeries g :=
  funext (taylorCoeff_add hf hg)

/-- The Taylor series of a product of functions analytic at `0` is the product of their Taylor
series. -/
theorem taylorSeries_mul {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) : taylorSeries (f * g) = taylorSeries f * taylorSeries g := by
  ext m
  rw [coeff_taylorSeries, taylorCoeff_mul hf hg, MvPowerSeries.coeff_mul]
  rfl

theorem taylorSeries_const (c : ℂ) :
    taylorSeries (fun _ : Fin n → ℂ => c) = MvPowerSeries.C c := by
  ext m
  rw [coeff_taylorSeries, taylorCoeff_const, MvPowerSeries.coeff_C]

/-- The power series expansion of a function analytic at `0`: near `0`, `f z` is the sum over
`k` of the homogeneous parts `∑_{|m| = k} taylorCoeff f m • zᵐ`. -/
theorem eventually_hasSum_taylorCoeff {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 0, HasSum (fun k : ℕ => ∑ m ∈ Finset.univ.image (exponentOf (n := n) (k := k)),
      taylorCoeff f m * m.prod fun i v => z i ^ v) (f z) := by
  obtain ⟨p, r, hr⟩ := hf
  filter_upwards [Metric.eball_mem_nhds (0 : Fin n → ℂ) hr.r_pos] with z hz
  have hsum := hr.hasSum_iteratedFDeriv (x := 0) hz
  rw [zero_add] at hsum
  refine hsum.congr_fun fun k => ?_
  have hfact : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [iteratedFDeriv_apply_diag_eq_sum_taylorCoeff, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfact,
    one_mul]

/-- A function analytic at `0` whose Taylor coefficients all vanish vanishes near `0`. -/
theorem eventuallyEq_zero_of_taylorCoeff_eq_zero {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ m, taylorCoeff f m = 0) : f =ᶠ[𝓝 0] 0 := by
  filter_upwards [eventually_hasSum_taylorCoeff hf] with z hz
  simp only [h, zero_mul, Finset.sum_const_zero] at hz
  exact hz.unique hasSum_zero

namespace holomorphicGerms

/-! ### The Taylor embedding -/

theorem taylorSeries_analyticRep_ofAnalyticAt (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    taylorSeries (analyticRep (ofAnalyticAt f hf)) = taylorSeries f :=
  taylorSeries_congr (analyticRep_ofAnalyticAt f hf)

/-- The Taylor ring homomorphism `𝒪_{ℂⁿ,0} → ℂ⟦z₁, …, zₙ⟧`, sending a convergent germ to the
Taylor series at `0` of any of its representatives. -/
noncomputable def taylorMap : holomorphicGerms n →+* MvPowerSeries (Fin n) ℂ where
  toFun g := taylorSeries (analyticRep g)
  map_zero' := by
    change taylorSeries (analyticRep (ofAnalyticAt (fun _ => 0) analyticAt_const)) = 0
    rw [taylorSeries_analyticRep_ofAnalyticAt, taylorSeries_const, map_zero]
  map_one' := by
    change taylorSeries (analyticRep (ofAnalyticAt (fun _ => 1) analyticAt_const)) = 1
    rw [taylorSeries_analyticRep_ofAnalyticAt, taylorSeries_const, map_one]
  map_add' g h := by
    obtain ⟨f₁, h₁, rfl⟩ := exists_eq_ofAnalyticAt g
    obtain ⟨f₂, h₂, rfl⟩ := exists_eq_ofAnalyticAt h
    change taylorSeries (analyticRep (ofAnalyticAt (f₁ + f₂) (h₁.add h₂))) = _
    simp only [taylorSeries_analyticRep_ofAnalyticAt, taylorSeries_add h₁ h₂]
  map_mul' g h := by
    obtain ⟨f₁, h₁, rfl⟩ := exists_eq_ofAnalyticAt g
    obtain ⟨f₂, h₂, rfl⟩ := exists_eq_ofAnalyticAt h
    change taylorSeries (analyticRep (ofAnalyticAt (f₁ * f₂) (h₁.mul h₂))) = _
    simp only [taylorSeries_analyticRep_ofAnalyticAt, taylorSeries_mul h₁ h₂]

theorem taylorMap_apply (g : holomorphicGerms n) : taylorMap g = taylorSeries (analyticRep g) :=
  rfl

@[simp]
theorem taylorMap_ofAnalyticAt (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    taylorMap (ofAnalyticAt f hf) = taylorSeries f :=
  taylorSeries_analyticRep_ofAnalyticAt f hf

theorem coeff_taylorMap (g : holomorphicGerms n) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (taylorMap g) = taylorCoeff (analyticRep g) m :=
  rfl

/-- The constant coefficient of the Taylor series of a germ is its value at `0`. -/
theorem constantCoeff_taylorMap (g : holomorphicGerms n) :
    MvPowerSeries.constantCoeff (taylorMap g) = evalAtZero g := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorMap,
    evalAtZero_eq_analyticRep, taylorCoeff_zero]

/-- A convergent germ is determined by its Taylor series. -/
theorem taylorMap_injective : Function.Injective (taylorMap (n := n)) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  have h : analyticRep g =ᶠ[𝓝 0] 0 :=
    eventuallyEq_zero_of_taylorCoeff_eq_zero (analyticAt_analyticRep g) fun m => by
      rw [← coeff_taylorMap, hg, map_zero]
  rw [← ofAnalyticAt_analyticRep g]
  exact Subtype.ext (Germ.coe_eq.2 h)

/-- `holomorphicGerms n` is an integral domain, since it embeds in the domain of formal power
series. -/
instance : IsDomain (holomorphicGerms n) :=
  haveI : IsDomain (MvPowerSeries (Fin n) ℂ) := NoZeroDivisors.to_isDomain _
  Function.Injective.isDomain taylorMap taylorMap_injective

end holomorphicGerms

end MathlibExt.SeveralComplexVariables
