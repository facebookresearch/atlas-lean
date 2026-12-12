/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Rational stationary moments and their semidefinite constraints

Finite polynomial expansions identify truncated coefficient sums with rational moments.
Summability and a firing/unfiring equivalence give the stationary moment equations.
Normalization cancels the positive denominator on the support, and weighted Gram
matrices give the moment and coordinate-localizing constraints.

## Main declarations

* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.multiIndices`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.momentMatrixIndices`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.localMatrixIndices`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.monomialEval`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.polyEval`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.polyCoeff`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.stoichVec`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.IsStationarySolution`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.gPoly`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.dotTrunc`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.momentMatrix`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.localMatrix`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.spectrahedron`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.rationalMomentVec`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.rationalMomentVec_mem_spectrahedron`

## References

Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona,
"Bounding the stationary distributions of the chemical master equation via
mathematical programming", The Journal of Chemical Physics 151 (2019), 034109,
https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468v4,
https://arxiv.org/abs/1702.05468v4: Assumption 1, Lemmas 3 and 5.
-/

@[expose] public section

namespace WantedExt.Biology.ChemicalMasterMomentBoundsWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open scoped BigOperators

/-- Multi-indices `β : Fin n → ℕ` of total degree at most `d`, as a `Finset`. -/
def multiIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
    (fun β => (∑ i, β i) ≤ d)

/-- Moment-matrix index set: multi-indices with `2 * |β| ≤ d`, i.e. `|β| ≤ ⌊d/2⌋`. -/
def momentMatrixIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
    (fun β => 2 * (∑ i, β i) ≤ d)

/-- Localizing-matrix index set: multi-indices with `2 * |β| + 1 ≤ d`,
i.e. `|β| ≤ ⌊(d-1)/2⌋`. -/
def localMatrixIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
    (fun β => 2 * (∑ i, β i) + 1 ≤ d)

/-- The monomial `x^β = ∏ i, x i ^ β i` at a count vector `x`, as a real number. -/
noncomputable def monomialEval {n : ℕ} (x β : Fin n → ℕ) : ℝ :=
  ∏ i, (x i : ℝ) ^ β i

/-- Evaluation of a real multivariate polynomial at a count vector. -/
noncomputable def polyEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℕ) : ℝ :=
  MvPolynomial.eval (fun i => (x i : ℝ)) p

/-- The coefficient of `x^β` in a real multivariate polynomial. -/
noncomputable def polyCoeff {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (β : Fin n → ℕ) : ℝ :=
  p.coeff (Finsupp.equivFunOnFinite.symm β)

/-- The net stoichiometric vector `v_j = prod j - src j` of reaction `j`,
the change in molecule numbers when it fires. -/
def stoichVec {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m)) (j : Fin m) :
    Fin n → ℤ :=
  fun i => (N.prod j i : ℤ) - (N.src j i : ℤ)

/-- `π` is a stationary solution of the chemical master equation of the stochastic reaction
network `crn` on the state space `S`: `π ≥ 0`, `π` vanishes off `S`, `∑_x π(x) = 1`, and at every
`x ∈ S` the flux out `π(x) ∑_j a_j(x)` equals the flux in `∑_j π(w_j) a_j(w_j)` over the reactions
`j` with `prod_j ≤ x`, where `w_j = x - prod_j + src_j` is the state from which reaction `j` leads
to `x` and `a_j` is the propensity of `crn`. -/
def IsStationarySolution {n m : ℕ} (crn : StochasticCRN (Fin n) (Fin m))
    (S : Set (Fin n → ℕ)) (π : (Fin n → ℕ) → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧
  (∀ x ∉ S, π x = 0) ∧
  HasSum π 1 ∧
  ∀ x ∈ S, π x * (∑ j, crn.propensity j x) =
    ∑ j ∈ Finset.univ.filter (fun j => crn.network.prod j ≤ x),
      π (crn.network.unfire j x) * crn.propensity j (crn.network.unfire j x)

/-- The polynomial `g_α(x) = ∑ j, b j x * ((x + v_j)^α - x^α)`, where
`v_j = prod j - src j` is the net stoichiometric vector of reaction `j`. The shifted monomial is
`∏ i, (X i + C (prod - src))^α i`. -/
noncomputable def gPoly {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (α : Fin n → ℕ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j, (b j * (((∏ i, (MvPolynomial.X i +
      MvPolynomial.C ((stoichVec N j i : ℝ))) ^ α i)) -
    (∏ i, (MvPolynomial.X i) ^ α i)))

/-- Truncated dot product `∑_{|β| ≤ d'} c β * y β` of a coefficient vector `c`
with a moment vector `y`. -/
noncomputable def dotTrunc {n : ℕ} (c y : (Fin n → ℕ) → ℝ) (d : ℕ) : ℝ :=
  ∑ β ∈ multiIndices n d, c β * y β

/-- The moment matrix `[M^0_d(y)]_{αβ} = y_{α+β}` over `|α|, |β| ≤ ⌊d/2⌋`. -/
noncomputable def momentMatrix {n : ℕ} (y : (Fin n → ℕ) → ℝ) (d : ℕ) :
    Matrix ↥(momentMatrixIndices n d) ↥(momentMatrixIndices n d) ℝ :=
  fun α β => y (α.1 + β.1)

/-- The localizing matrix `[M^i_d(y)]_{αβ} = y_{α+β+e_i}` over
`|α|, |β| ≤ ⌊(d-1)/2⌋`, where `e_i` is the `i`-th unit multi-index. -/
noncomputable def localMatrix {n : ℕ} (y : (Fin n → ℕ) → ℝ) (d : ℕ)
    (i : Fin n) :
    Matrix ↥(localMatrixIndices n d) ↥(localMatrixIndices n d) ℝ :=
  fun α β => y (α.1 + β.1 + Function.update (0 : Fin n → ℕ) i 1)

/-- The spectrahedron `E^d`: moment vectors `y` satisfying the moment equations
`y^T g_α = 0` for `|α| + d_b ≤ d + 1` (i.e. `|α| ≤ d - d_b + 1`), the
normalization `y^T s = 1` summed over `|β| ≤ d`, and the
semidefinite constraints `M^i_d(y) ⪰ 0` for `i = 0, 1, …, n`. -/
def spectrahedron {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b _d_s d : ℕ) : Set ((Fin n → ℕ) → ℝ) :=
  {y | (∀ α : Fin n → ℕ, (∑ i, α i) + d_b ≤ d + 1 →
      dotTrunc (fun β => polyCoeff (gPoly N b α) β) y d = 0) ∧
    dotTrunc (fun β => polyCoeff s β) y d = 1 ∧
    Matrix.PosSemidef (momentMatrix y d) ∧
    ∀ i, Matrix.PosSemidef (localMatrix y d i)}

/-- The rational-moment vector `z_β = ⟨x^β/s⟩_π
= ∑' x, π x * (x^β / s x)` of a stationary solution `π`. -/
noncomputable def rationalMomentVec {n : ℕ} (π : (Fin n → ℕ) → ℝ)
    (s : MvPolynomial (Fin n) ℝ) : (Fin n → ℕ) → ℝ :=
  fun β => ∑' x, π x * (monomialEval x β / polyEval s x)

private theorem mem_multiIndices_iff {n d : ℕ} (β : Fin n → ℕ) :
    β ∈ multiIndices n d ↔ (∑ i, β i) ≤ d := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (β j))
    (Finset.mem_univ i)).trans h)

private theorem monomialEval_add {n : ℕ} (x α β : Fin n → ℕ) :
    monomialEval x (α + β) = monomialEval x α * monomialEval x β := by
  simp only [monomialEval, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem monomialEval_unit {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    monomialEval x (Function.update (0 : Fin n → ℕ) i 1) = (x i : ℝ) := by
  classical
  simp [monomialEval, Function.update_apply]

private theorem polyEval_eq_sum {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ β : Fin n → ℕ, d < (∑ i, β i) → polyCoeff p β = 0)
    (x : Fin n → ℕ) :
    polyEval p x = ∑ β ∈ multiIndices n d, polyCoeff p β * monomialEval x β := by
  classical
  let e := Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)
  let t := p.support.map e.toEmbedding
  have ht : t ⊆ multiIndices n d := by
    intro β hβ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hβ
    apply (mem_multiIndices_iff _).mpr
    by_contra h
    have hz := hp (e a) (Nat.lt_of_not_ge h)
    have hn := MvPolynomial.mem_support_iff.mp ha
    exact hn (by simpa [polyCoeff, e] using hz)
  calc
    polyEval p x = ∑ β ∈ t, polyCoeff p β * monomialEval x β := by
      simp [polyEval, MvPolynomial.eval, MvPolynomial.eval₂_eq', t,
        Finset.sum_map, polyCoeff, monomialEval, e]
    _ = ∑ β ∈ multiIndices n d, polyCoeff p β * monomialEval x β := by
      apply Finset.sum_subset ht
      intro β _ hβ
      have hz : polyCoeff p β = 0 := by
        apply not_ne_iff.mp
        intro h
        apply hβ
        exact Finset.mem_map.mpr ⟨e.symm β, MvPolynomial.mem_support_iff.mpr h,
          e.apply_symm_apply β⟩
      rw [hz, zero_mul]

private theorem polyCoeff_eq_zero_of_degree {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (β : Fin n → ℕ) (hβ : d < ∑ i, β i) :
    polyCoeff p β = 0 := by
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  have he : (∑ i ∈ (Finsupp.equivFunOnFinite.symm β).support,
      (Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by
    change (Finsupp.equivFunOnFinite.symm β).sum (fun _ v => v) = _
    simpa using Finsupp.equivFunOnFinite_symm_sum β
  rw [he]
  exact hp.trans_lt hβ

private theorem dotTrunc_rational_eq_tsum {n d : ℕ} (p s : MvPolynomial (Fin n) ℝ)
    (π : (Fin n → ℕ) → ℝ)
    (hp : ∀ β : Fin n → ℕ, d < (∑ i, β i) → polyCoeff p β = 0)
    (hA : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d →
      Summable fun x => π x * (monomialEval x β / polyEval s x)) :
    dotTrunc (fun β => polyCoeff p β) (rationalMomentVec π s) d =
      ∑' x, π x * (polyEval p x / polyEval s x) := by
  classical
  have hsum (β : Fin n → ℕ) (hβ : β ∈ multiIndices n d) :
      Summable fun x => polyCoeff p β * (π x * (monomialEval x β / polyEval s x)) :=
    (hA β ((mem_multiIndices_iff β).mp hβ)).mul_left _
  unfold dotTrunc rationalMomentVec
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum]
  apply tsum_congr
  intro x
  rw [polyEval_eq_sum p hp x, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

private theorem normalization {n d : ℕ} (s : MvPolynomial (Fin n) ℝ)
    (π : (Fin n → ℕ) → ℝ) (S : Set (Fin n → ℕ))
    (hs : s.totalDegree ≤ d) (hs_pos : ∀ x ∈ S, 0 < polyEval s x)
    (hπ : ∀ x ∉ S, π x = 0) (hπsum : HasSum π 1)
    (hA : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d →
      Summable fun x => π x * (monomialEval x β / polyEval s x)) :
    dotTrunc (fun β => polyCoeff s β) (rationalMomentVec π s) d = 1 := by
  rw [dotTrunc_rational_eq_tsum s s π (polyCoeff_eq_zero_of_degree s hs) hA]
  calc
    (∑' x, π x * (polyEval s x / polyEval s x)) = ∑' x, π x := by
      apply tsum_congr
      intro x
      by_cases hx : x ∈ S
      · rw [div_self (hs_pos x hx).ne', mul_one]
      · rw [hπ x hx, zero_mul]
    _ = 1 := hπsum.tsum_eq

private theorem rational_gram_psd {n : ℕ} {I : Type*}
    (π : (Fin n → ℕ) → ℝ) (s : MvPolynomial (Fin n) ℝ)
    (w : (Fin n → ℕ) → ℝ) (a : I → Fin n → ℕ)
    (hweight : ∀ x, 0 ≤ π x * (w x / polyEval s x))
    (hA : ∀ i j, Summable fun x =>
      π x * (w x * monomialEval x (a i + a j) / polyEval s x)) :
    Matrix.PosSemidef (fun i j => ∑' x,
      π x * (w x * monomialEval x (a i + a j) / polyEval s x)) := by
  classical
  apply PosSemidef.of_hasSum (L := .unconditional _)
    (f := fun x i j => π x * (w x / polyEval s x) *
      (monomialEval x (a i) * monomialEval x (a j)))
  · apply Pi.hasSum.mpr
    intro i
    apply Pi.hasSum.mpr
    intro j
    convert (hA i j).hasSum using 1
    ext x
    rw [monomialEval_add]
    ring
  · intro x
    have h := (Matrix.posSemidef_vecMulVec_self_star (fun i => monomialEval x (a i))).smul
      (hweight x)
    have he : (fun i j => π x * (w x / polyEval s x) *
        (monomialEval x (a i) * monomialEval x (a j))) =
        (π x * (w x / polyEval s x)) •
          Matrix.vecMulVec (fun i => monomialEval x (a i))
            (star (fun i => monomialEval x (a i))) := by
      ext i j
      simp [Matrix.vecMulVec, Matrix.smul_apply, smul_eq_mul]
    exact he.symm ▸ h

private theorem moment_psd {n d : ℕ} (π : (Fin n → ℕ) → ℝ)
    (s : MvPolynomial (Fin n) ℝ) (S : Set (Fin n → ℕ))
    (hπ : ∀ x, 0 ≤ π x) (hπS : ∀ x ∉ S, π x = 0)
    (hs : ∀ x ∈ S, 0 < polyEval s x)
    (hA : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d + 1 →
      Summable fun x => π x * (monomialEval x β / polyEval s x)) :
    Matrix.PosSemidef (momentMatrix (rationalMomentVec π s) d) := by
  classical
  have hg := rational_gram_psd (I := ↥(momentMatrixIndices n d)) π s (fun _ => 1)
    (fun a => a.1)
  simp only [one_mul] at hg
  apply hg
  · intro x
    by_cases hx : x ∈ S
    · exact mul_nonneg (hπ x) (div_nonneg zero_le_one (hs x hx).le)
    · rw [hπS x hx, zero_mul]
  · intro a b
    apply hA
    have ha := (Finset.mem_filter.mp a.2).2
    have hb := (Finset.mem_filter.mp b.2).2
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega

private theorem local_psd {n d : ℕ} (π : (Fin n → ℕ) → ℝ)
    (s : MvPolynomial (Fin n) ℝ) (S : Set (Fin n → ℕ))
    (hπ : ∀ x, 0 ≤ π x) (hπS : ∀ x ∉ S, π x = 0)
    (hs : ∀ x ∈ S, 0 < polyEval s x)
    (hA : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d + 1 →
      Summable fun x => π x * (monomialEval x β / polyEval s x)) (i : Fin n) :
    Matrix.PosSemidef (localMatrix (rationalMomentVec π s) d i) := by
  classical
  have hunit (x : Fin n → ℕ) (a b : Fin n → ℕ) :
      (x i : ℝ) * monomialEval x (a + b) =
        monomialEval x (a + b + Function.update (0 : Fin n → ℕ) i 1) := by
    rw [monomialEval_add x (a + b), monomialEval_unit, mul_comm]
  change Matrix.PosSemidef (fun (a b : ↥(localMatrixIndices n d)) => ∑' x, π x *
    (monomialEval x (a.1 + b.1 + Function.update (0 : Fin n → ℕ) i 1) / polyEval s x))
  simp_rw [← hunit]
  apply rational_gram_psd (I := ↥(localMatrixIndices n d)) π s
    (fun x => (x i : ℝ)) (fun a => a.1)
  · intro x
    by_cases hx : x ∈ S
    · exact mul_nonneg (hπ x) (div_nonneg (Nat.cast_nonneg _) (hs x hx).le)
    · rw [hπS x hx, zero_mul]
  · intro a b
    simp_rw [hunit]
    apply hA
    have ha := (Finset.mem_filter.mp a.2).2
    have hb := (Finset.mem_filter.mp b.2).2
    have he : (∑ j, Function.update (0 : Fin n → ℕ) i 1 j) = 1 := by
      simp [Function.update_apply, Finset.sum_ite_eq']
    simp only [Pi.add_apply, Finset.sum_add_distrib, he]
    omega

private def firingEquiv {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m)) (j : Fin m) :
    {x : Fin n → ℕ // N.src j ≤ x} ≃ {x : Fin n → ℕ // N.prod j ≤ x} where
  toFun x := ⟨N.fire j x, fun i => by simp [ReactionNetwork.fire]⟩
  invFun x := ⟨N.unfire j x, fun i => by simp [ReactionNetwork.unfire]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have hx := x.2 i
    simp only [ReactionNetwork.fire, ReactionNetwork.unfire]
    dsimp at hx
    omega
  right_inv x := by
    apply Subtype.ext
    funext i
    have hx := x.2 i
    simp only [ReactionNetwork.fire, ReactionNetwork.unfire]
    dsimp at hx
    omega

private theorem stationary_flux {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (rate : Fin m → (Fin n → ℕ) → ℝ) (π f : (Fin n → ℕ) → ℝ)
    (hrate : ∀ j x, 0 ≤ rate j x) (hπ : ∀ x, 0 ≤ π x) (hf : ∀ x, 0 ≤ f x)
    (hzero : ∀ j x, ¬ N.src j ≤ x → rate j x = 0)
    (hbal : ∀ x, π x * (∑ j, rate j x) =
      ∑ j ∈ Finset.univ.filter (fun j => N.prod j ≤ x),
        π (N.unfire j x) * rate j (N.unfire j x))
    (hout : ∀ j, Summable fun x => π x * rate j x * f x) :
    (∑' x, ∑ j, (π x * rate j x * f (N.fire j x) - π x * rate j x * f x)) = 0 := by
  classical
  let u (j : Fin m) (x : Fin n → ℕ) :=
    if N.prod j ≤ x then π (N.unfire j x) * rate j (N.unfire j x) * f x else 0
  have hu (j : Fin m) (x : Fin n → ℕ) : 0 ≤ u j x := by
    dsimp [u]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hπ _) (hrate _ _)) (hf _)
    · exact le_rfl
  have hb (x : Fin n → ℕ) : ∑ j, u j x = ∑ j, π x * rate j x * f x := by
    simp only [u, ← Finset.sum_filter, ← Finset.sum_mul, ← hbal, Finset.mul_sum]
  have ht : Summable fun x => ∑ j, u j x :=
    (summable_sum (fun j (_ : j ∈ Finset.univ) => hout j)).congr (fun x => (hb x).symm)
  have hi (j : Fin m) : Summable (u j) :=
    Summable.of_nonneg_of_le (hu j)
      (fun x => Finset.single_le_sum (fun k _ => hu k x) (Finset.mem_univ j)) ht
  have hv (j : Fin m) : HasSum (fun x => π x * rate j x * f (N.fire j x)) (∑' x, u j x) := by
    let e := firingEquiv N j
    have huP : HasSum (fun x : {x : Fin n → ℕ // N.prod j ≤ x} => u j x)
        (∑' x, u j x) := by
      apply (hasSum_subtype_iff_of_support_subset (s := {x | N.prod j ≤ x}) ?_).mpr
        (hi j).hasSum
      intro x hx
      by_contra h
      have hn : ¬ N.prod j ≤ x := h
      exact hx (by simp only [u, hn, ite_false])
    have huE := e.hasSum_iff.mpr huP
    have he : ∀ x : {x : Fin n → ℕ // N.src j ≤ x},
        u j (e x) = π x * rate j x * f (N.fire j x) := by
      intro x
      have hinv := congrArg Subtype.val (e.left_inv x)
      change N.unfire j (N.fire j x) = x.1 at hinv
      dsimp [u]
      rw [ite_eq_left (e x).2]
      change π (N.unfire j (N.fire j x)) * rate j (N.unfire j (N.fire j x)) *
        f (N.fire j x) = _
      rw [hinv]
    have hvE : HasSum (fun x : {x : Fin n → ℕ // N.src j ≤ x} =>
        π x * rate j x * f (N.fire j x)) (∑' x, u j x) := huE.congr_fun (fun x => (he x).symm)
    apply (hasSum_subtype_iff_of_support_subset
      (f := fun x => π x * rate j x * f (N.fire j x)) (s := {x | N.src j ≤ x}) ?_).mp hvE
    intro x hx
    by_contra h
    exact hx (by dsimp; rw [hzero j x h, mul_zero, zero_mul])
  have hs : (∑ j, ∑' x, u j x) = ∑ j, ∑' x, π x * rate j x * f x := by
    rw [← Summable.tsum_finsetSum (fun j _ => hi j),
      ← Summable.tsum_finsetSum (fun j _ => hout j)]
    exact tsum_congr hb
  rw [Summable.tsum_finsetSum (fun j _ => (hv j).summable.sub (hout j))]
  simp_rw [Summable.tsum_sub (hv _).summable (hout _), (hv _).tsum_eq]
  rw [Finset.sum_sub_distrib, hs, sub_self]

private theorem summable_rational_poly {n d : ℕ} (p s : MvPolynomial (Fin n) ℝ)
    (π : (Fin n → ℕ) → ℝ) (hp : p.totalDegree ≤ d)
    (hA : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d →
      Summable fun x => π x * (monomialEval x β / polyEval s x)) :
    Summable fun x => π x * (polyEval p x / polyEval s x) := by
  classical
  have hsum (β : Fin n → ℕ) (hβ : β ∈ multiIndices n d) :
      Summable fun x => polyCoeff p β * (π x * (monomialEval x β / polyEval s x)) :=
    (hA β ((mem_multiIndices_iff β).mp hβ)).mul_left _
  apply (summable_sum hsum).congr
  intro x
  rw [polyEval_eq_sum p (polyCoeff_eq_zero_of_degree p hp) x,
    Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

private theorem balance_everywhere {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (rate : Fin m → (Fin n → ℕ) → ℝ) (π : (Fin n → ℕ) → ℝ)
    (S : Set (Fin n → ℕ)) (hπS : ∀ x ∉ S, π x = 0)
    (hS : ∀ j x, x ∈ S → rate j x ≠ 0 → N.fire j x ∈ S)
    (hbal : ∀ x ∈ S, π x * (∑ j, rate j x) =
      ∑ j ∈ Finset.univ.filter (fun j => N.prod j ≤ x),
        π (N.unfire j x) * rate j (N.unfire j x)) :
    ∀ x, π x * (∑ j, rate j x) =
      ∑ j ∈ Finset.univ.filter (fun j => N.prod j ≤ x),
        π (N.unfire j x) * rate j (N.unfire j x) := by
  classical
  intro x
  by_cases hx : x ∈ S
  · exact hbal x hx
  · rw [hπS x hx, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hp := (Finset.mem_filter.mp hj).2
    have hi := congrArg Subtype.val ((firingEquiv N j).right_inv ⟨x, hp⟩)
    change N.fire j (N.unfire j x) = x at hi
    by_cases hy : N.unfire j x ∈ S
    · have hz : rate j (N.unfire j x) = 0 := by
        by_contra hz
        exact hx (hi ▸ hS j _ hy hz)
      rw [hz, mul_zero]
    · rw [hπS _ hy, zero_mul]

private theorem moment_equation {n m d_b d : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (rate : Fin m → (Fin n → ℕ) → ℝ) (S : Set (Fin n → ℕ))
    (π : (Fin n → ℕ) → ℝ) (b : Fin m → MvPolynomial (Fin n) ℝ)
    (s : MvPolynomial (Fin n) ℝ)
    (hrate : ∀ j x, 0 ≤ rate j x) (hzero : ∀ j x, ¬ N.src j ≤ x → rate j x = 0)
    (hπ : ∀ x, 0 ≤ π x) (hπS : ∀ x ∉ S, π x = 0)
    (hS : ∀ j x, x ∈ S → rate j x ≠ 0 → N.fire j x ∈ S)
    (ha_rat : ∀ j x, x ∈ S → rate j x = polyEval (b j) x / polyEval s x)
    (hb_deg : ∀ j, (b j).totalDegree ≤ d_b)
    (hbal : ∀ x ∈ S, π x * (∑ j, rate j x) =
      ∑ j ∈ Finset.univ.filter (fun j => N.prod j ≤ x),
        π (N.unfire j x) * rate j (N.unfire j x))
    (hA1 : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d + 1 →
      Summable fun x => π x * (monomialEval x β / polyEval s x))
    (α : Fin n → ℕ) (hα : (∑ i, α i) + d_b ≤ d + 1)
    (hg : ∀ β : Fin n → ℕ, d < (∑ i, β i) → polyCoeff (gPoly N b α) β = 0) :
    dotTrunc (fun β => polyCoeff (gPoly N b α) β) (rationalMomentVec π s) d = 0 := by
  classical
  have hout (j : Fin m) : Summable fun x => π x * rate j x * monomialEval x α := by
    let p : MvPolynomial (Fin n) ℝ := b j * ∏ i, MvPolynomial.X i ^ α i
    have hd : p.totalDegree ≤ d + 1 := by
      have hm : (∏ i, (MvPolynomial.X i ^ α i : MvPolynomial (Fin n) ℝ)).totalDegree ≤
          ∑ i, α i := by
        simpa using MvPolynomial.totalDegree_finsetProd Finset.univ
          (fun i => (MvPolynomial.X i ^ α i : MvPolynomial (Fin n) ℝ))
      exact (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add (hb_deg j) hm).trans (by omega))
    apply (summable_rational_poly p s π hd hA1).congr
    intro x
    by_cases hx : x ∈ S
    · have he : polyEval p x = polyEval (b j) x * monomialEval x α := by
        simp [p, polyEval, monomialEval]
      rw [he, ha_rat j x hx]
      ring
    · rw [hπS x hx, zero_mul, zero_mul, zero_mul]
  have hflux := stationary_flux N rate π (fun x => monomialEval x α) hrate hπ
    (fun x => Finset.prod_nonneg (fun i _ => pow_nonneg (Nat.cast_nonneg _) _)) hzero
    (balance_everywhere N rate π S hπS hS hbal) hout
  rw [dotTrunc_rational_eq_tsum (gPoly N b α) s π hg
    (fun β hβ => hA1 β (by omega))]
  rw [← hflux]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ S
  · have he : polyEval (gPoly N b α) x =
        ∑ j, polyEval (b j) x * ((∏ i, ((x i : ℝ) + (stoichVec N j i : ℝ)) ^ α i) -
          monomialEval x α) := by
      simp [polyEval, gPoly, monomialEval]
    rw [he, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have ha := ha_rat j x hx
    calc
      π x * (polyEval (b j) x * ((∏ i, ((x i : ℝ) + (stoichVec N j i : ℝ)) ^ α i) -
          monomialEval x α) / polyEval s x) =
          π x * rate j x * ((∏ i, ((x i : ℝ) + (stoichVec N j i : ℝ)) ^ α i) -
            monomialEval x α) := by rw [ha]; ring
      _ = π x * rate j x * monomialEval (N.fire j x) α -
          π x * rate j x * monomialEval x α := by
        by_cases hz : rate j x = 0
        · simp [hz]
        · have hsrc : N.src j ≤ x := by
            by_contra h
            exact hz (hzero j x h)
          have heval (i : Fin n) : (N.fire j x i : ℝ) =
              (x i : ℝ) + (stoichVec N j i : ℝ) := by
            simp only [ReactionNetwork.fire, stoichVec, Nat.cast_add,
              Nat.cast_sub (hsrc i), Int.cast_sub, Int.cast_natCast]
            ring
          simp_rw [← heval]
          rw [← monomialEval]
          ring
  · simp [hπS x hx]

/-- **Moment equations and outer SDP approximation for stationary solutions of the chemical
master equation.** Consider a stochastic reaction network `crn` with `n` species and `m` reactions,
whose propensities `a_j` are nonnegative and vanish unless the reactants of reaction `j` are present
(the fields of `StochasticCRN`), on a state space `S ⊆ ℕ^n` closed under firing a reaction with
nonzero propensity, the operative content of the source's conservative rate matrix. On `S` the
propensities are rational, `a_j = b_j / s`, with polynomials `b_j` of degree at most `d_b` and a
common denominator `s`, positive on `S`, of degree at most `d_s ≤ d`. Let `π` be a stationary
solution (`πQ = 0`, `IsStationarySolution`) with finite rational moments `z_β = ⟨x^β/s⟩` for
`|β| ≤ d + 1` (Assumption 1), and assume the source's degree claim `deg g_α = |α| + d_b - 1`,
in the form that `g_α` has no coefficient beyond degree `d` when `|α| + d_b ≤ d + 1`.
Then the rational-moment vector `z` satisfies the moment equations
`z^T g_α = 0` for `|α| ≤ d - d_b + 1` (Lemma 3) and lies in the spectrahedron `E^d` (Lemma 5).

Source: Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona,
"Bounding the stationary distributions of the chemical master equation via
mathematical programming", The Journal of Chemical Physics 151 (2019), 034109,
https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468v4,
https://arxiv.org/abs/1702.05468v4: Assumption 1, Lemmas 3 and 5. -/
public theorem rationalMomentVec_mem_spectrahedron {n m : ℕ}
    (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s d : ℕ) (π : (Fin n → ℕ) → ℝ)
    (hS : ∀ j x, x ∈ S → crn.propensity j x ≠ 0 → crn.network.fire j x ∈ S)
    (ha_rat : ∀ j x, x ∈ S → crn.propensity j x = polyEval (b j) x / polyEval s x)
    (hs_pos : ∀ x ∈ S, 0 < polyEval s x)
    (hb_deg : ∀ j, (b j).totalDegree ≤ d_b)
    (hs_deg : s.totalDegree ≤ d_s)
    (hds_d : d_s ≤ d)
    (hstat : IsStationarySolution crn S π)
    (hA1 : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d + 1 →
      Summable fun x => π x * (monomialEval x β / polyEval s x))
    (hg_supp : ∀ α : Fin n → ℕ, (∑ i, α i) + d_b ≤ d + 1 →
      ∀ β : Fin n → ℕ, d < (∑ i, β i) → polyCoeff (gPoly crn.network b α) β = 0) :
    rationalMomentVec π s ∈ spectrahedron crn.network b s d_b d_s d
    := by
  refine ⟨?_, normalization s π S (hs_deg.trans hds_d) hs_pos hstat.2.1 hstat.2.2.1
    (fun β hβ => hA1 β (by omega)),
    moment_psd π s S hstat.1 hstat.2.1 hs_pos hA1,
    fun i => local_psd π s S hstat.1 hstat.2.1 hs_pos hA1 i⟩
  intro α hα
  exact moment_equation crn.network crn.propensity S π b s crn.propensity_nonneg
    crn.propensity_eq_zero hstat.1 hstat.2.1 hS ha_rat hb_deg hstat.2.2.2 hA1 α hα
    (hg_supp α hα)

end WantedExt.Biology.ChemicalMasterMomentBoundsWanted
