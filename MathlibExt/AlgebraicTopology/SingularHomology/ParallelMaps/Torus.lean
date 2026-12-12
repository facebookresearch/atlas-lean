/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.ParallelMaps.Exactness
import Mathlib.Tactic

/-!
# Mapping tori for continuous self-maps

Use the quotient of the closed cylinder that identifies time zero at a point with time one
at its image. Reversing time identifies this convention with attaching by the identity at
zero and the self-map at one. The reference fiber is the time-one slice.
-/

@[expose] public noncomputable section
open CategoryTheory Topology AlgebraicTopology Set
open scoped unitInterval
namespace HomotopyCoequalizer
universe u
variable {X : TopCat.{u}} (h : X ⟶ X)

def seam (a b : I × X) : Prop := ∃ x : X, a = (0, x) ∧ b = (1, h x)
abbrev Torus := Quot (seam h)
def proj : C(I × X, Torus h) := ⟨Quot.mk _, continuous_quot_mk⟩
lemma glued (x : X) : proj h (0, x) = proj h (1, h x) := Quot.sound ⟨x, rfl, rfl⟩
abbrev fiber : X ⟶ TopCat.of (Torus h) := TopCat.ofHom
  ⟨fun x => proj h (1, x), (proj h).continuous.comp (continuous_const.prodMk continuous_id)⟩

private def toEnds : C(Torus h, Space (ContinuousMap.id X) h.hom) where
  toFun := Quot.lift (fun q => tube (ContinuousMap.id X) h.hom (unitInterval.symm q.1, q.2)) (by
    rintro _ _ ⟨x, rfl, rfl⟩; simp [tube, attach])
  continuous_toFun := continuous_quot_lift _ ((tube _ _).continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))

private def fromEnds : Space (ContinuousMap.id X) h.hom → Torus h
  | .base x => proj h (1, x)
  | .middle q => proj h (unitInterval.symm q.1.val, q.2)

private lemma from_tube (t : I) (x : X) : fromEnds h (tube (ContinuousMap.id X) h.hom (t,x)) =
    proj h (unitInterval.symm t,x) := by
  by_cases a : t = 0
  · subst t; simp [fromEnds, tube, attach]
  by_cases b : t = 1
  · subst t; simpa [fromEnds, tube, attach] using (glued h x).symm
  change fromEnds h (cylinderFn _ _ (t,x)) = _; simp [cylinderFn, a, b, fromEnds]

/-- **The mapping torus is the homotopy coequalizer of the identity and the self-map.**
Take the quotient of the closed cylinder by identifying $(0,x)$ with $(1,h(x))$. Reversal of
its interval coordinate gives a homeomorphism to the two-ended attachment by the identity
at zero and $h$ at one. The time-one fiber becomes the target inclusion. The self-map need
not be invertible.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151, for the quotient relation and
the homeomorphism. The explicit time reversal and time-one slice formula are derived here. -/
@[no_expose] def torusHomeo : Torus h ≃ₜ Space (ContinuousMap.id X) h.hom where
  toFun := toEnds h
  invFun := fromEnds h
  left_inv z := by
    induction z using Quot.ind with | _ q =>
      change fromEnds h (tube _ _ (unitInterval.symm q.1, q.2)) = _
      rw [from_tube, unitInterval.symm_symm]; rfl
  right_inv z := by
    cases z with
    | base x => change tube _ _ (unitInterval.symm 1,x) = _; simp [tube, attach]
    | middle q => change tube _ _ (unitInterval.symm (unitInterval.symm q.1.val),q.2) = _
                  rw [unitInterval.symm_symm]; exact interiorPt ..
  continuous_toFun := (toEnds h).continuous
  continuous_invFun := (continuous_iff _ _ _).mpr ⟨(fiber h).hom.continuous,
    ((proj h).continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd)).congr (fun q => (from_tube h q.1 q.2).symm)⟩

lemma torus_slice (x : X) : torusHomeo h (fiber h x) = incl (ContinuousMap.id X) h.hom x := by
  unfold torusHomeo; change tube _ _ (unitInterval.symm 1,x) = _; simp [tube, attach, incl]

private abbrev qIso : TopCat.of (Torus h) ≅ (cover (𝟙 X) h).X := TopCat.isoOfHomeo (torusHomeo h)
variable (R : AddCommGrpCat.{u}) (n : ℤ)
private abbrev homIso := (H R n).mapIso (qIso h)
abbrev Btor := (H R n).obj (TopCat.of (Torus h))

@[no_expose] def torusBoundary : Btor h R n →+ A X R (n - 1) :=
  (boundary (𝟙 X) h R n).comp (homIso h R n).hom.hom

/-- **The mapping-torus sequence uses identity minus the induced map on homology.** For a
continuous self-map $h$ and any abelian coefficient group the sequence from $H_n(X)$ to
$H_n(X)$, then $H_n(T_h)$, then $H_{n-1}(X)$ and $H_{n-1}(X)$, is exact at every interior
term. The two end maps are the identity minus the homomorphism induced by $h$. The map
from $H_n(X)$ to $H_n(T_h)$ is induced by the inclusion of the time-one slice.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed pp. 151–152, for the mapping-torus
specialization. The same formula for arbitrary abelian coefficients is derived here. -/
theorem torus_exact :
    Function.Exact (AddMonoidHom.id (A X R n) - induced h R n) ((H R n).map (fiber h)) ∧
    Function.Exact ((H R n).map (fiber h)) (torusBoundary h R n) ∧
    Function.Exact (torusBoundary h R n)
      (AddMonoidHom.id (A X R (n - 1)) - induced h R (n - 1)) := by
  have given := exact_sequence (𝟙 X) h R n
  have idn (k : ℤ) : induced (𝟙 X) R k = AddMonoidHom.id _ := congrArg AddCommGrpCat.Hom.hom
    ((H R k).map_id X)
  rw [idn, idn] at given
  have triangle : fiber h ≫ (qIso h).hom = j (𝟙 X) h := TopCat.ext (torus_slice h)
  have sq : (H R n).map (fiber h) ≫ (homIso h R n).hom = (H R n).map (j (𝟙 X) h) := by
    change _ ≫ (H R n).map _ = _; rw [← Functor.map_comp,triangle]
  let e := (homIso h R n).addCommGroupIsoToAddEquiv
  refine ⟨transport (AddEquiv.refl _) (AddEquiv.refl _) e (fun _ => rfl)
    (fun x => (ConcreteCategory.congr_hom sq x).symm) given.1, ?_, ?_⟩
  · exact transport (AddEquiv.refl _) e (AddEquiv.refl _)
      (fun x => (ConcreteCategory.congr_hom sq x).symm) (fun _ => rfl) given.2.1
  · exact transport e (AddEquiv.refl _) (AddEquiv.refl _) (fun _ => rfl) (fun _ => rfl) given.2.2

end HomotopyCoequalizer
