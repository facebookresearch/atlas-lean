/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.CappedTelescope
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Topology.Category.TopCat.EpiMono

/-!
# The relative homology of a finite telescope at its initial sphere
-/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicTopology
open scoped unitInterval

namespace CappedTelescope

variable {S : TopCat.{0}} (f : S ⟶ S)
abbrev Z := AddCommGrpCat.of ℤ
abbrev H (k : ℕ) := (singularHomologyFunctor AddCommGrpCat.{0} k).obj Z

private lemma injective_left {Y : TopCat} (u : S ⟶ Y) : Function.Injective (left u) := by
  classical
  let read : cyl u → Option S := Quot.lift (Sum.elim
    (fun z : S × unitInterval => if z.2 = 0 then some z.1 else none) (fun _ => none)) (by
      rintro _ _ ⟨x, rfl, rfl⟩; simp)
  intro x y e; have h := congrArg read e; simpa [read, left, MappingCylinder.source,
    MappingCylinder.cylinder] using h

instance mono_firstSpace (i : ℕ) : Mono (finite f i).hom := by
  cases i with
  | zero => exact inferInstanceAs (Mono (𝟙 S))
  | succ i => exact (TopCat.mono_iff_injective _).mpr (injective_left (bond f i))

abbrev pair (i : ℕ) : SSetPair := .of (TopCat.toSSet.map (finite f i).hom)

abbrev pairStep (i : ℕ) : pair f i ⟶ pair f (i + 1) :=
  SSetPair.homMk (𝟙 (TopCat.toSSet.obj S)) (TopCat.toSSet.map (extend f i).right) (by
    change 𝟙 _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ _
    rw [Category.id_comp, ← TopCat.toSSet.map_comp, Under.w])

/-- **Integral homology of an uncapped finite telescope.**
For any self-map of a space, the integral singular homology of each finite string of its
mapping cylinders is isomorphic in every degree to that of the last space. The isomorphism
uses successive cylinder retractions.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, printed p. 312, for the retractions used in Examples 3F.3–4.
The iterated singular homology identification is derived here. -/
def collapseIso (i k : ℕ) : (H k).obj (finite f i).right ≅ (H k).obj S := by
  induction i with
  | zero => exact Iso.refl _
  | succ i ih =>
    let u := bond f i
    exact singularHomologyℤMapIso k (back u) (right u)
      (MappingCylinder.deformation u.hom).toHomotopy.symm (ContinuousMap.Homotopy.refl _) ≪≫ ih

lemma collapseIso_hom (i k : ℕ) : (collapseIso f i k).hom = (H k).map (collapse f i) := by
  induction i with
  | zero => change 𝟙 _ = (H k).map (𝟙 _); simp
  | succ i ih =>
    change (H k).map (back (bond f i)) ≫ (collapseIso f i k).hom = (H k).map (_ ≫ _)
    rw [Functor.map_comp, ih]

lemma collapseIsIso (i k : ℕ) : IsIso ((H k).map (collapse f i)) := by
  rw [← collapseIso_hom]; infer_instance

lemma power_action (p k : ℕ) (deg : (H k).map f = p • 𝟙 _) (i : ℕ) :
    (H k).map (((End.of f) ^ i).asHom) = p ^ i • 𝟙 _ := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, End.mul_asHom, Functor.map_comp, ih, deg,
      Preadditive.nsmul_comp, Category.id_comp, smul_smul, pow_succ, Nat.mul_comm p]

/-- **The first inclusion acts by the product of the degrees.**
Suppose a self-map acts as multiplication by $p$ on integral homology in a fixed degree.
In the last-space coordinate, including the initial space into its $i$-strip telescope acts
as multiplication by $p^i$ in that degree, including the identity for the empty string.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Examples 3F.3–4, printed p. 312, for degree maps on a sphere.
The coordinate formula for a general self-map acting by a scalar is derived here. -/
lemma first_action (p k : ℕ) (deg : (H k).map f = p • 𝟙 _) (i : ℕ) :
    (H k).map (finite f i).hom ≫ (collapseIso f i k).hom = p ^ i • 𝟙 _ := by
  rw [collapseIso_hom, ← Functor.map_comp, first_collapse, power_action f p k deg]

variable {n : ℕ} (g : TopCat.sphere.{0} n ⟶ TopCat.sphere n)

lemma mono_first (hn : n ≠ 0) {p : ℕ} (hp : p ≠ 0) (deg : (H n).map g = p • 𝟙 _) (i k : ℕ) :
    Mono ((H k).map (finite g i).hom) := by
  by_cases hk : k = 0
  · subst k
    let e := spherePositiveH0Iso Z n hn
    have h : (H 0).map g ≫ e.hom = e.hom := by
      exact TopCat.singularHomologyMap_comp_singularHomology₀ε g Z
    have h' : (H 0).map g = 1 • 𝟙 _ := by
      rw [one_smul, ← cancel_mono e.hom, Category.id_comp]; exact h
    have eq := first_action g 1 0 h' i; simp only [one_pow, one_smul] at eq
    exact mono_of_mono_fac eq
  · by_cases e : k = n
    · subst k
      let coord := sphereHomologyDiagonalIso Z n hn
      have hz : Mono (p ^ i • 𝟙 ((H n).obj (TopCat.sphere n))) := by
        apply (AddCommGrpCat.mono_iff_injective _).mpr
        intro a b eq; apply (AddCommGrpCat.mono_iff_injective coord.hom).mp inferInstance
        have h := congrArg coord.hom eq
        change coord.hom.hom (p ^ i • a) = coord.hom.hom (p ^ i • b) at h
        rw [map_nsmul, map_nsmul] at h; exact (nsmul_right_injective (pow_ne_zero _ hp)) h
      exact mono_of_mono_fac (first_action g p n deg i)
    · exact (isZero_sphereHomology_of_ne Z n k hk e).mono _

lemma onto_rel (hn : n ≠ 0) {p : ℕ} (hp : p ≠ 0) (deg : (H n).map g = p • 𝟙 _) (i k : ℕ) :
    Epi ((pair g i).homologyπ Z k) := by
  cases k with
  | zero => infer_instance
  | succ k =>
    let P := pair g i
    have : Mono (SSet.homologyMap P.hom Z k) := mono_first g hn hp deg i k
    exact (P.homology_exact₃ Z (k + 1) k).epi_f (by
      dsimp; rw [← cancel_mono (SSet.homologyMap P.hom Z k),
        P.homologyδ_comp Z (k + 1) k rfl, zero_comp])

end CappedTelescope
