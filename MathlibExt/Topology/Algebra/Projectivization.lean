/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Projectivization

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Topology of projective spaces

This file studies the quotient topology on the projective space `ℙ K V` of a topological vector
space `V` (`Projectivization.instTopologicalSpace`).

* `Projectivization.affineOpen f` and `Projectivization.ratio f g`: for continuous linear
  functionals `f` and `g` on `V`, the set of lines on which `f` does not vanish is open
  (`Projectivization.isOpen_affineOpen`), and `[v] ↦ g v / f v` is a well-defined function that
  is continuous on it (`Projectivization.continuousOn_ratio`). For `V = ι → K` and coordinate
  functionals these sets are the domains of the standard affine charts, which cover `ℙ K V`
  (`Projectivization.iUnion_affineOpen_proj`), and these functions are the ratios of homogeneous
  coordinates.
* `Projectivization.t2Space`: `ℙ K V` is Hausdorff when continuous linear functionals separate
  the points of `V`, for instance for any normed space over `ℝ` or `ℂ`. Two nonzero vectors span
  the same line exactly when all the `2 × 2` minors `f v * g w - f w * g v` vanish
  (`Projectivization.mk_eq_mk_iff_forall_dual`), which is a closed condition.
* `Projectivization.secondCountableTopology`: `ℙ K V` is second countable when `V` is.
* `Projectivization.compactSpace`: for a finite-dimensional normed space `V` over `ℝ` or `ℂ`,
  `ℙ K V` is compact. The quotient map restricted to the unit sphere of `V` is a continuous
  surjection from a compact space (`Projectivization.exists_mk_sphere_eq`).
* `Projectivization.pathConnectedSpace`: for a nontrivial topological vector space `V` over `ℝ`
  or `ℂ`, `ℙ K V` is path-connected: two distinct points `[v]` and `[w]` are joined by the
  path `t ↦ [(1 - t) v + t w]`.
* `Projectivization.zeroLocus S`: for a set `S` of polynomials in the variables `σ`, the set of
  points `[v]` of `ℙ K (σ → K)` at which every `F ∈ S` vanishes, for every representative `v`.
  When the polynomials in `S` are homogeneous, it can be tested on any representative
  (`Projectivization.mk_mem_zeroLocus`) and is a closed set (`Projectivization.isClosed_zeroLocus`);
  for finitely many variables over `ℝ` or `ℂ` it is therefore a compact set
  (`Projectivization.isCompact_zeroLocus`).

In particular complex projective space `ℙ ℂ (Fin (n + 1) → ℂ)` is a compact, path-connected,
second countable Hausdorff space, and the common zero locus in it of any set of homogeneous
polynomials is compact.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter I, Section 3 (the topology of projective space
  and the compactness of projective curves).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Topology Function Metric
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace Projectivization

private theorem exists_smul_eq_rep {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (v : V) (hv : v ≠ 0) : ∃ a : K, a ≠ 0 ∧ (mk K v hv).rep = a • v := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  exact ⟨a, a.ne_zero, ha.symm⟩

/-! ### Second countability -/

/-- The projective space of a second countable topological vector space is second countable. -/
instance secondCountableTopology {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [ContinuousConstSMul Kˣ V] [SecondCountableTopology V] :
    SecondCountableTopology (ℙ K V) :=
  have : SecondCountableTopology {v : V // v ≠ 0} :=
    inferInstanceAs (SecondCountableTopology ({0}ᶜ : Set V))
  isOpenQuotientMap_mk'.secondCountableTopology

/-! ### Zero loci of homogeneous polynomials -/

section ZeroLocus

variable {K : Type*} [Field K] {σ : Type*}

/-- The set of points `[v]` of `ℙ K (σ → K)` such that every polynomial `F ∈ S` vanishes at
every representative `v`. For homogeneous polynomials it is enough to test one representative
(`Projectivization.mk_mem_zeroLocus`). -/
def zeroLocus (S : Set (MvPolynomial σ K)) : Set (ℙ K (σ → K)) :=
  {p | ∀ F ∈ S, ∀ (v : σ → K) (hv : v ≠ 0), mk K v hv = p → MvPolynomial.eval v F = 0}

/-- Membership of `[v]` in the zero locus of a set of homogeneous polynomials can be tested on the
representative `v`. -/
theorem mk_mem_zeroLocus {S : Set (MvPolynomial σ K)} (hS : ∀ F ∈ S, ∃ d, F.IsHomogeneous d)
    (v : σ → K) (hv : v ≠ 0) :
    mk K v hv ∈ zeroLocus S ↔ ∀ F ∈ S, MvPolynomial.eval v F = 0 := by
  refine ⟨fun h F hF ↦ h F hF v hv rfl, fun h F hF w hw hwv ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (mk_eq_mk_iff' K w v hw hv).1 hwv
  obtain ⟨d, hd⟩ := hS F hF
  rw [hd.eval_smul, h F hF, mul_zero]

/-- The common zero locus in `ℙ K (σ → K)` of a set of homogeneous polynomials over a Hausdorff
topological field is closed. -/
theorem isClosed_zeroLocus [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {S : Set (MvPolynomial σ K)} (hS : ∀ F ∈ S, ∃ d, F.IsHomogeneous d) :
    IsClosed (zeroLocus S) := by
  rw [← isQuotientMap_mk'.isClosed_preimage]
  have : mk' K ⁻¹' zeroLocus S =
      ⋂ F ∈ S, {v : {v : σ → K // v ≠ 0} | MvPolynomial.eval (v : σ → K) F = 0} := by
    ext v
    simp [mk'_eq_mk, mk_mem_zeroLocus hS]
  rw [this]
  exact isClosed_biInter fun F _ ↦
    isClosed_eq ((MvPolynomial.continuous_eval F).comp continuous_subtype_val) continuous_const

end ZeroLocus

section Field

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] [ContinuousSMul 𝕜 V]

/-! ### Affine opens and ratios of linear functionals -/

/-- For a continuous linear functional `f` on a vector space `V` over a nontrivially normed field
`𝕜`, the set of points `[v]` of `ℙ 𝕜 V` with `f v ≠ 0`. This condition does not depend on the
choice of `v` (`Projectivization.mk_mem_affineOpen`). -/
def affineOpen (f : V →L[𝕜] 𝕜) : Set (ℙ 𝕜 V) :=
  {p | f p.rep ≠ 0}

/-- The function `[v] ↦ g v / f v` on `ℙ 𝕜 V`, for continuous linear functionals `f` and `g` on a
vector space `V` over a nontrivially normed field `𝕜`. It does not depend on the choice of `v`
(`Projectivization.ratio_mk`), and is `0` where `f` vanishes. -/
def ratio (f g : V →L[𝕜] 𝕜) (p : ℙ 𝕜 V) : 𝕜 :=
  g p.rep / f p.rep

omit [ContinuousSMul 𝕜 V] in
/-- Over a nontrivially normed field, the line spanned by a nonzero vector `v` lies in
`affineOpen f` exactly when `f v ≠ 0`. -/
@[simp]
theorem mk_mem_affineOpen (f : V →L[𝕜] 𝕜) (v : V) (hv : v ≠ 0) :
    mk 𝕜 v hv ∈ affineOpen f ↔ f v ≠ 0 := by
  obtain ⟨a, ha, h⟩ := exists_smul_eq_rep (K := 𝕜) v hv
  simp [affineOpen, h, ha]

omit [ContinuousSMul 𝕜 V] in
/-- Over a nontrivially normed field, the value of `ratio f g` at the line spanned by a nonzero
vector `v` is `g v / f v`. -/
@[simp]
theorem ratio_mk (f g : V →L[𝕜] 𝕜) (v : V) (hv : v ≠ 0) :
    ratio f g (mk 𝕜 v hv) = g v / f v := by
  obtain ⟨a, ha, h⟩ := exists_smul_eq_rep (K := 𝕜) v hv
  simp only [ratio, h, map_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ ha

omit [ContinuousSMul 𝕜 V] in
/-- Over a nontrivially normed field, the set of lines on which a continuous linear functional
does not vanish is open. -/
theorem isOpen_affineOpen (f : V →L[𝕜] 𝕜) : IsOpen (affineOpen f) := by
  rw [← isQuotientMap_mk'.isOpen_preimage]
  have : mk' 𝕜 ⁻¹' affineOpen f = {v : {v : V // v ≠ 0} | f v ≠ 0} := by
    ext v
    simp [mk'_eq_mk]
  rw [this]
  exact isOpen_ne_fun (f.continuous.comp continuous_subtype_val) continuous_const

/-- For continuous linear functionals `f` and `g` on a vector space `V` over a nontrivially normed
field `𝕜` with continuous scalar multiplication (`[ContinuousSMul 𝕜 V]`), the ratio
`[v] ↦ g v / f v` is continuous on the affine open set where `f` does not vanish. -/
theorem continuousOn_ratio (f g : V →L[𝕜] 𝕜) : ContinuousOn (ratio f g) (affineOpen f) := by
  refine (isOpen_affineOpen f).continuousOn_iff.2 fun p hp ↦ ?_
  induction p using ind with | h v hv => ?_
  rw [mk_mem_affineOpen] at hp
  rw [← mk'_eq_mk 𝕜 ⟨v, hv⟩, ← isOpenQuotientMap_mk'.continuousAt_comp_iff]
  have hcomp : ratio f g ∘ mk' 𝕜 = fun w : {v : V // v ≠ 0} ↦ g w / f w := by
    ext w
    simp [mk'_eq_mk]
  rw [hcomp]
  exact ((g.continuous.comp continuous_subtype_val).continuousAt).div
    ((f.continuous.comp continuous_subtype_val).continuousAt) hp

omit [ContinuousSMul 𝕜 V] in
/-- For a nontrivially normed field `𝕜` and any index type `ι`, the affine open sets of the
coordinate functionals cover `ℙ 𝕜 (ι → 𝕜)`. -/
theorem iUnion_affineOpen_proj {ι : Type*} :
    ⋃ i : ι, affineOpen (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i) = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  induction p using ind with | h v hv => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact mem_iUnion.2 ⟨i, by simpa using hi⟩

/-! ### Separation -/

omit [ContinuousSMul 𝕜 V] in
/-- Over a nontrivially normed field `𝕜`, two nonzero vectors `v` and `w` define the same point of
`ℙ 𝕜 V` if and only if `f v * g w = f w * g v` for all continuous linear functionals `f` and `g`,
when these separate the points of `V`. -/
theorem mk_eq_mk_iff_forall_dual [SeparatingDual 𝕜 V] {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk 𝕜 v hv = mk 𝕜 w hw ↔ ∀ f g : V →L[𝕜] 𝕜, f v * g w = f w * g v := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩ f g
    simp only [map_smul, smul_eq_mul]
    ring
  · intro h
    obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hw
    refine ⟨g v / g w, (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun f ↦ ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hg, h f g, mul_comm]

/-- The projective space of a topological vector space whose points are separated by continuous
linear functionals is Hausdorff. -/
instance t2Space [SeparatingDual 𝕜 V] : T2Space (ℙ 𝕜 V) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk']
  have : {q : {v : V // v ≠ 0} × {v : V // v ≠ 0} | mk' 𝕜 q.1 = mk' 𝕜 q.2} =
      ⋂ (f : V →L[𝕜] 𝕜) (g : V →L[𝕜] 𝕜),
        {q | f q.1 * g q.2 = f q.2 * g q.1} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, mk'_eq_mk, mk_eq_mk_iff_forall_dual]
  rw [this]
  refine isClosed_iInter fun f ↦ isClosed_iInter fun g ↦ isClosed_eq ?_ ?_ <;> fun_prop

end Field

/-! ### Compactness and connectedness over `ℝ` and `ℂ` -/

section RCLike

variable {𝕜 V : Type*} [RCLike 𝕜]

section Normed

variable [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Every point of the projective space of a normed space over `ℝ` or `ℂ` is the line spanned by
a vector of norm `1`. -/
theorem exists_mk_sphere_eq (p : ℙ 𝕜 V) :
    ∃ u : sphere (0 : V) 1, mk 𝕜 (u : V) (ne_zero_of_mem_unit_sphere u) = p := by
  induction p using ind with | h v hv => ?_
  have hnorm : ‖((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  exact ⟨⟨_, mem_sphere_zero_iff_norm.2 hnorm⟩, (mk_eq_mk_iff' 𝕜 _ _ _ _).2 ⟨_, rfl⟩⟩

/-- The projective space of a finite-dimensional normed space over `ℝ` or `ℂ` is compact. -/
instance compactSpace [FiniteDimensional 𝕜 V] : CompactSpace (ℙ 𝕜 V) := by
  have : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V
  have : CompactSpace (sphere (0 : V) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let s : sphere (0 : V) 1 → ℙ 𝕜 V := fun u ↦ mk 𝕜 (u : V) (ne_zero_of_mem_unit_sphere u)
  have hs : Continuous s := continuous_mk continuous_subtype_val _
  have hsurj : Surjective s := fun p ↦ exists_mk_sphere_eq p
  exact ⟨hsurj.range_eq ▸ isCompact_range hs⟩

/-- The common zero locus of a set of homogeneous polynomials in finitely many variables over `ℝ`
or `ℂ` is a compact subset of projective space. -/
theorem isCompact_zeroLocus {σ : Type*} [Finite σ] {S : Set (MvPolynomial σ 𝕜)}
    (hS : ∀ F ∈ S, ∃ d, F.IsHomogeneous d) : IsCompact (zeroLocus S) :=
  have := Fintype.ofFinite σ
  (isClosed_zeroLocus hS).isCompact

end Normed

variable [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V]

/-- The projective space of a nontrivial topological vector space over `ℝ` or `ℂ` is
path-connected. -/
instance pathConnectedSpace [Nontrivial V] : PathConnectedSpace (ℙ 𝕜 V) where
  nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨mk 𝕜 v hv⟩
  joined p q := by
    by_cases hpq : p = q
    · exact hpq ▸ Joined.refl p
    have hind := (linearIndependent_pair_iff_ne (K := 𝕜)).2 hpq
    have hne (t : unitInterval) :
        ((1 - (t : ℝ) : ℝ) : 𝕜) • p.rep + ((t : ℝ) : 𝕜) • q.rep ≠ 0 := by
      intro h
      have := (LinearIndependent.pair_iff.1 hind) _ _ h
      have h0 : (t : ℝ) = 0 := by exact_mod_cast this.2
      have h1 : (1 - (t : ℝ) : ℝ) = 0 := by exact_mod_cast this.1
      linarith
    refine ⟨⟨⟨fun t ↦ mk 𝕜 _ (hne t), continuous_mk (by fun_prop) hne⟩, ?_, ?_⟩⟩
    · simp
    · simp

end RCLike

end Projectivization
