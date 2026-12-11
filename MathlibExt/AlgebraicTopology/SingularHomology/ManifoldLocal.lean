/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Geometry.Manifold.ChartedSpace
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision
import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import MathlibExt.Topology.Homeomorph.Set

/-!
# The rank-one local homology module of a topological manifold

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  pp. 234–235, local orientations and the paragraph on ring coefficients after Proposition 3.25.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite Set Metric TopologicalSpace ContinuousMap

universe u

namespace AlgebraicTopology

namespace ManifoldLocalHomology

variable (R : Type u) [CommRing R]

private abbrev reg := ModuleCat.of R R

private def evalOne : coyoneda.obj (op (reg R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun T => (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf R ℤ T).toEquiv).toIso)
    (fun _ => rfl)

private theorem separator : IsSeparator (reg R) :=
  (isSeparator_iff_faithful_coyoneda_obj _).mpr (Functor.Faithful.of_iso (evalOne R).symm)

private local instance presentable : IsFinitelyPresentable.{u} (reg R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun _ _ _ => preservesColimitsOfShape_of_natIso (evalOne R).symm⟩

private local instance excisive :
    (singularHomologyIntData.{u} (ModuleCat.{u} R) (reg R)).IsExcisive where
  isIso_map_excision := by
    intro z X A B h
    apply NatIso.isIso_map_int_of_nat (fun n => relativeSingularHomologyFunctor _ (reg R) n)
      (relativeSingularHomologyIntFunctor _ (reg R)) (relativeSingularHomologyNatToIntIso _ (reg R))
    · exact fun n => isIso_excisionHomologyMapULift (reg R) (separator R) X A B (reg R) h n
    · exact fun i hi => isZero_relativeSingularHomologyIntFunctor_of_neg _ (reg R) i hi _
    · exact fun i hi => isZero_relativeSingularHomologyIntFunctor_of_neg _ (reg R) i hi _

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Restrict a chart to a ball in its target, then identify that ball with the whole model.
private theorem fullChart (M : TopCat.{u}) (n : ℕ) [ChartedSpace (E n) M] (x : M) :
    ∃ U : Opens M, x ∈ U ∧ Nonempty (U ≃ₜ E n) := by
  let e := chartAt (E n) x
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (chart_target_mem_nhds (E n) x)
  let B := Metric.ball (e x) r
  let U : Opens M := ⟨e.symm '' B, e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hB⟩
  have hxU : x ∈ U := ⟨e x, Metric.mem_ball_self hr, e.left_inv (mem_chart_source _ _)⟩
  let c := OpenPartialHomeomorph.univBall (e x) r
  let t : E n ≃ₜ B := (Homeomorph.Set.univ _).symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _).symm).trans
      (c.toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target _ hr))))
  exact ⟨U, hxU, ⟨(e.symm.homeomorphOfImageSubsetSource hB rfl).symm.trans t.symm⟩⟩

private def chartPuncture {M : TopCat.{u}} {x : M} {U : Set M} (hx : x ∈ U) {n : ℕ}
    (e : U ≃ₜ E n) : (({x}ᶜ ∩ U : Set M)) ≃ₜ ({0}ᶜ : Set (E n)) := by
  let p : U := ⟨x, hx⟩
  let b := e.trans (Homeomorph.subRight (e p))
  let c : ({x}ᶜ ∩ U : Set M) ≃ₜ ({0}ᶜ ∩ univ : Set (E n)) :=
    (b.trans (Homeomorph.Set.univ _).symm).inter fun z => by
      change z.1 ≠ p.1 ↔ e z - e p ≠ 0
      exact not_congr (Subtype.ext_iff.symm.trans (e.injective.eq_iff.symm.trans sub_eq_zero.symm))
  exact c.trans (Homeomorph.setCongr (inter_univ _))

private def punctureToSphere (m : ℕ) : ({0}ᶜ : Set (E (m + 1))) ≃ₕ TopCat.sphere.{u} m := by
  let S := sphere (0 : E (m + 1)) 1
  letI := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  let collapse := (ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))).some
  exact (homeomorphUnitSphereProd (E (m + 1))).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl S).prodCongr collapse).trans
      ((Homeomorph.prodUnique S Unit).trans Homeomorph.ulift.symm).toHomotopyEquiv)

end ManifoldLocalHomology

open ManifoldLocalHomology in
/-- **Top local homology of a Hausdorff locally Euclidean space.** Let $n$ be a nonnegative
integer and $M$ a Hausdorff space locally homeomorphic to open subsets of $\mathbb R^n$.
For every commutative ring $R$ with identity and every $x\in M$, the relative singular homology
module $H_n(M,M\setminus\{x\};R)$ is isomorphic to $R$ as an $R$-module. No second-countability
hypothesis or choice of local orientation is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 234–235, local orientations and ring coefficients after
Proposition 3.25. -/
theorem nonempty_manifoldLocalHomology_linearEquiv (R : Type u) [CommRing R] (M : TopCat.{u})
    (n : ℕ) [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :
    Nonempty (↑((relativeSingularHomologyFunctor.{u} (ModuleCat.{u} R) (ModuleCat.of R R) n).obj
      (TopPair.ofSubset (X := M) ({x}ᶜ : Set M))) ≃ₗ[R] R) := by
  let := presentable R
  let := excisive R
  let A : Set M := {x}ᶜ
  obtain ⟨U, hx, ⟨e⟩⟩ := fullChart M n x
  let P := excisionSourcePair M A U
  have hc : (univ : Set M) ⊆ interior A ∪ interior (U : Set M) := by
    rw [show interior A = A from isOpen_compl_singleton.interior_eq, U.isOpen.interior_eq]
    intro y _
    by_cases h : y = x
    · exact Or.inr (h ▸ hx)
    · exact Or.inl h
  let ex := (excisionHomologyIsoULift (reg R) (separator R) M A U (reg R) hc n).symm
  refine ⟨(ex ≪≫ (?_ : (relativeSingularHomologyFunctor (ModuleCat R) (reg R) n).obj P ≅
    reg R)).toLinearEquiv⟩
  letI : ContractibleSpace P.fst := e.contractibleSpace
  cases n with
  | zero =>
    letI : Subsingleton U := e.injective.subsingleton
    letI : IsEmpty P.snd := ⟨fun y => y.2.1 (congrArg Subtype.val
      (Subsingleton.elim (⟨y.1, y.2.2⟩ : U) ⟨x, hx⟩))⟩
    exact (singularHomologyEmptyPairObjIso _ (reg R) P 0).symm ≪≫
      singularHomologyZeroIso_of_contractible _ (reg R) P.fst
  | succ m =>
    let h := (chartPuncture hx e).toHomotopyEquiv.trans (punctureToSphere.{u} m)
    exact relativeSingularHomologyReducedIsoOfContractibleAmbient _ (reg R) P m ≪≫
      reducedSingularHomologyMapIso _ m (TopCat.ofHom h.toFun) (TopCat.ofHom h.invFun)
        h.left_inv.some h.right_inv.some (reg R) ≪≫ reducedSphereHomologyIso (reg R) m

/-- **Top local homology of a second-countable topological manifold.** Let $n$ be a nonnegative
integer, $M$ a Hausdorff second-countable space locally homeomorphic to open subsets of
$\mathbb R^n$, and $R$ a commutative ring with identity. For every $x\in M$, the relative
homology module $H_n(M,M\setminus\{x\};R)$ is isomorphic to $R$ as an $R$-module.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 234–235, including the ring-coefficient discussion after Proposition
3.25. Second countability is part of the manifold convention here, not needed in the proof. -/
theorem nonempty_manifoldLocalHomology_linearEquiv_of_secondCountable
    (R : Type u) [CommRing R] (M : TopCat.{u}) (n : ℕ)
    [T2Space M] [_hsc : SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (x : M) :
    Nonempty (↑((relativeSingularHomologyFunctor.{u} (ModuleCat.{u} R) (ModuleCat.of R R) n).obj
      (TopPair.ofSubset (X := M) ({x}ᶜ : Set M))) ≃ₗ[R] R) :=
  nonempty_manifoldLocalHomology_linearEquiv R M n x

end AlgebraicTopology
