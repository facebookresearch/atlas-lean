/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.MappingTorusRepresentations
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic

/-! # A stable-letter presentation from a presentation of the fiber -/
noncomputable section
open Set Function CategoryTheory FundamentalGroup
namespace MappingTorusPresentation

universe u v
variable {ι : Type u}

-- `none` is the decreasing-time loop; `some i` is a fiber letter.
@[expose]
public def relators (R : Set (FreeGroup ι)) (word : ι → FreeGroup ι) : Set (FreeGroup (Option ι)) :=
  FreeGroup.map some '' R ∪ range (fun i ↦ FreeGroup.of none * FreeGroup.of (some i) *
    (FreeGroup.of none)⁻¹ * (FreeGroup.map some (word i))⁻¹)
private lemma lift_map {A : Type*} [Group A] (L : Option ι → A) (w : FreeGroup ι) :
    FreeGroup.lift L (FreeGroup.map some w) = FreeGroup.lift (fun i ↦ L (some i)) w := by
  have eq : (FreeGroup.lift L).comp (FreeGroup.map some) = FreeGroup.lift (fun i ↦ L (some i)) := by
    apply FreeGroup.ext_hom; intro i; change FreeGroup.lift _ (FreeGroup.map _ (.of i)) = _
    rw [FreeGroup.map.of]; rfl
  exact DFunLike.congr_fun eq w
private lemma lift_present (R : Set (FreeGroup ι)) {A : Type*} [Group A]
    (p : PresentedGroup R →* A) (w : FreeGroup ι) :
    FreeGroup.lift (fun i ↦ p (PresentedGroup.of i)) w = p (PresentedGroup.mk R w) := by
  have eq : FreeGroup.lift (fun i ↦ p (PresentedGroup.of i)) = p.comp (PresentedGroup.mk R) := by
    apply FreeGroup.ext_hom; intro i; rw [FreeGroup.lift_apply_of]; rfl
  exact DFunLike.congr_fun eq w
private lemma twist_hom {A B : Type*} [Group A] [Group B] (p : A →* B) (s : B) :
    ∃ q : A →* B, ∀ a, q a = s * p a * s⁻¹ := ⟨(MulAut.conj s).toMonoidHom.comp p, fun _ ↦ rfl⟩

/-- **Attaching the mapping-torus stable letter to a presentation of the fiber.**
For a based self-map of a path-connected space, keep the fiber generators and relators.
Adjoin a generator $t$ and, for each fiber generator $a$, the relation $tat^{-1}=w_a$,
where $w_a$ represents its image under the induced endomorphism. The letters in the
resulting presentation represent the included fiber loops and the decreasing-time loop.

Source: Derived for the presentations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 11, p. 53. -/
public theorem presentation {X : Type v} [TopologicalSpace X] [PathConnectedSpace X]
    (f : C(X, X)) (b : X) (hb : f b = b) (R : Set (FreeGroup ι))
    (e : PresentedGroup R ≃* FundamentalGroup X b) (w : ι → FreeGroup ι)
    (hw : ∀ i, e (PresentedGroup.mk R (w i)) = mapOfEq f hb (e (PresentedGroup.of i))) :
    ∃ E : PresentedGroup (relators R w) ≃* FundamentalGroup _ (fiber f b),
      E (.of none) = stable f b hb ∧ ∀ i, E (.of (some i)) = map (fiber f) b (e (.of i)) := by
  let j := (map (fiber f) b).comp e.toMonoidHom
  let t := stable f b hb
  let L : Option ι → FundamentalGroup _ (fiber f b) := fun k ↦ k.elim t (fun i ↦ j (.of i))
  have ok : ∀ r ∈ relators R w, FreeGroup.lift L r = 1 := by
    rintro _ (⟨r, hr, rfl⟩ | ⟨i, rfl⟩)
    · rw [lift_map]; change FreeGroup.lift (fun i ↦ j (.of i)) r = _
      rw [lift_present, PresentedGroup.one_of_mem hr, map_one]
    · rw [map_mul, map_mul, map_mul, map_inv, map_inv, lift_map]
      simp only [FreeGroup.lift_apply_of]
      change t * j (.of i) * t⁻¹ * (FreeGroup.lift (fun k ↦ j (.of k)) (w i))⁻¹ = 1
      rw [lift_present]; change stable f b hb * map _ b _ * _ * (map _ b (e _))⁻¹ = 1
      rw [conjugates, hw]; exact mul_inv_cancel _
  let A := PresentedGroup.toGroup ok
  let R' := relators R w
  let inn := (PresentedGroup.mk R').comp (FreeGroup.map some)
  have in_ev (i) : inn (.of i) = PresentedGroup.of (some i) :=
    congrArg (PresentedGroup.mk R') (FreeGroup.map.of)
  have eval_w (z : FreeGroup ι) : FreeGroup.lift (fun i ↦ PresentedGroup.of (rels := R')
    (some i)) z = inn z := by
    have eq : FreeGroup.lift (fun i ↦ PresentedGroup.of (rels := R') (some i)) = inn := by
      apply FreeGroup.ext_hom; intro i; rw [FreeGroup.lift_apply_of]; exact (in_ev i).symm
    exact DFunLike.congr_fun eq z
  let inc := PresentedGroup.toGroup (rels := R) (f := fun i ↦ PresentedGroup.of (rels := R')
    (some i)) (fun q h ↦
    (eval_w q).trans (PresentedGroup.one_of_mem (rels := R') (Or.inl ⟨q, h, rfl⟩)))
  let φ := inc.comp e.symm.toMonoidHom
  let T : PresentedGroup R' := PresentedGroup.of none
  obtain ⟨c, hc⟩ := twist_hom inc T
  have rel : c = (φ.comp (mapOfEq f hb)).comp e.toMonoidHom := by
    apply PresentedGroup.ext; intro i; rw [hc]
    change T * PresentedGroup.of (some i) * T⁻¹ = φ (mapOfEq f hb (e (.of i)))
    rw [← hw]; change _ = inc (e.symm (e _)); rw [e.symm_apply_apply]
    have k :=
      PresentedGroup.one_of_mem (rels :=
      R') (Or.inr ⟨i, rfl⟩ : FreeGroup.of none * FreeGroup.of (some i) *
      (FreeGroup.of none)⁻¹ * (FreeGroup.map some (w i))⁻¹ ∈ relators R w)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at k
    exact (eq_of_mul_inv_eq_one k) |>.trans ((eval_w _).symm.trans (lift_present R inc _))
  have valid (g) : T * φ g * T⁻¹ = φ (mapOfEq f hb g) := by
    obtain ⟨z, rfl⟩ := e.surjective g
    change T * inc (e.symm (e z)) * T⁻¹ = _; rw [e.symm_apply_apply]
    exact (hc z).symm.trans (DFunLike.congr_fun rel z)
  obtain ⟨B, ⟨hB, hT⟩, uniq⟩ := (representations f b hb φ T).mpr valid
  have AB : A.comp inc = j := by
    apply PresentedGroup.ext; intro i; exact PresentedGroup.toGroup.of ok
  have left : B.comp A = MonoidHom.id _ := by
    apply PresentedGroup.ext; rintro (_|i)
    · exact (congrArg B (PresentedGroup.toGroup.of ok (x := none))).trans hT
    · refine (congrArg B (PresentedGroup.toGroup.of ok (x := some i))).trans ?_
      change B (j (.of i)) = PresentedGroup.of (some i)
      have h := DFunLike.congr_fun hB (e (.of i)); change _ = inc (e.symm (e _)) at h
      exact h.trans (congrArg inc (e.symm_apply_apply _))
  have right : A.comp B = MonoidHom.id _ := by
    have unique := (representations f b hb (map (fiber f) b) t).mpr (conjugates f b hb)
    apply unique.unique
    · constructor
      · ext1 g; obtain ⟨z, rfl⟩ := e.surjective g
        change A (B (map _ _ (e z))) = _
        have h := DFunLike.congr_fun hB (e z); change _ = inc (e.symm (e z)) at h
        rw [e.symm_apply_apply] at h
        exact (congrArg A h).trans (DFunLike.congr_fun AB z)
      · exact (congrArg A hT).trans (PresentedGroup.toGroup.of ok)
    · exact ⟨rfl, rfl⟩
  exact ⟨MonoidHom.toMulEquiv A B left right, PresentedGroup.toGroup.of ok,
    fun _ ↦ PresentedGroup.toGroup.of ok⟩

end MappingTorusPresentation
end
