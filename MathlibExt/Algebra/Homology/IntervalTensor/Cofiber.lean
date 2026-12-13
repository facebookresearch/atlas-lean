/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.IntervalTensor.Correspondence
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Tactic

/-!
# Comparison with the homotopy-cofiber cylinder
-/

public noncomputable section
open CategoryTheory Category Limits HomologicalComplex Preadditive
namespace ChainComplex.IntervalTensor
universe u
variable {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ)

private abbrev arrow := biprod.lift (𝟙 C) (-𝟙 C)

private lemma arrow_inr : arrow C ≫ homotopyCofiber.inr (arrow C) =
    cylinder.ι₀ C - cylinder.ι₁ C := by
  have e : arrow C = biprod.inl - biprod.inr :=
    biprod.hom_ext _ _ (by simp [arrow]) (by simp [arrow])
  exact (congrArg (· ≫ homotopyCofiber.inr (arrow C)) e).trans (sub_comp ..)

private def cofiberTrack : Homotopy (cylinder.ι₀ C) (cylinder.ι₁ C) :=
  Homotopy.equivSubZero.symm ((Homotopy.ofEq (arrow_inr C).symm).trans
    (homotopyCofiber.inrCompHomotopy (arrow C) (fun j => ⟨j + 1, rfl⟩)))

private lemma cofiberTrack_hom (i : ℕ) :
    (cofiberTrack C).hom i (i + 1) = cylinder.inlX C i (i + 1) rfl := by
  simp [cofiberTrack, Homotopy.equivSubZero,
    homotopyCofiber.inrCompHomotopy_hom (arrow C) _ i (i + 1) rfl]

private def forward : tensor R C ⟶ C.cylinder := assemble (cofiberTrack C).symm
private def back : C.cylinder ⟶ tensor R C :=
  cylinder.desc (endpoint C false) (endpoint C true) (track C).symm

private lemma endpoint_forward (v : Bool) : endpoint C v ≫ forward C =
    if v then cylinder.ι₁ C else cylinder.ι₀ C := by
  apply HomologicalComplex.hom_ext; intro n
  rw [comp_f, endpoint_f, forward, vertex_assemble]; cases v <;> rfl

private lemma edge_forward (n : ℕ) :
    edge C n ≫ (forward C).f (n + 1) = -cylinder.inlX C n (n + 1) rfl := by
  rw [forward, edge_assemble, Homotopy.symm_hom, cofiberTrack_hom]

private lemma shifted_back (n : ℕ) :
    cylinder.inlX C n (n + 1) rfl ≫ (back C).f (n + 1) = -edge C n := by
  unfold back cylinder.inlX cylinder.desc
  rw [homotopyCofiber.inlX_desc_f (arrow C) _ _ n (n + 1) rfl]
  simp [Homotopy.equivSubZero, track_succ]

private lemma forward_back : forward C ≫ back C = 𝟙 _ := by
  apply HomologicalComplex.hom_ext; intro n; apply degree_ext C
  · intro v; change ((endpoint C v).f n ≫ (forward C ≫ back C).f n) = _
    have e : endpoint C v ≫ forward C ≫ back C = endpoint C v := by
      rw [← assoc, endpoint_forward]; cases v <;> simp [back]
    simpa only [comp_f, id_f, comp_id, endpoint_f] using congrArg (fun m => m.f n) e
  · intro j e; cases e; simp [← assoc, edge_forward, shifted_back]

private lemma back_forward : back C ≫ forward C = 𝟙 _ := by
  have e : homotopyCofiber.inr (arrow C) ≫ back C ≫ forward C = homotopyCofiber.inr (arrow C) := by
    apply biprod.hom_ext'
    · change cylinder.ι₀ C ≫ back C ≫ forward C = cylinder.ι₀ C
      change cylinder.ι₀ C ≫ cylinder.desc _ _ _ ≫ _ = _
      rw [cylinder.ι₀_desc_assoc, endpoint_forward]; rfl
    · change cylinder.ι₁ C ≫ back C ≫ forward C = cylinder.ι₁ C
      change cylinder.ι₁ C ≫ cylinder.desc _ _ _ ≫ _ = _
      rw [cylinder.ι₁_desc_assoc, endpoint_forward]; rfl
  apply HomologicalComplex.hom_ext; intro n
  have bot : cylinder.inrX C n ≫ (back C ≫ forward C).f n =
      cylinder.inrX C n ≫ (𝟙 C.cylinder : C.cylinder ⟶ C.cylinder).f n := by
    simpa only [comp_f, homotopyCofiber.inr_f, id_f, comp_id] using congrArg (fun m => m.f n) e
  cases n with
  | zero => exact homotopyCofiber.ext_from_X' (arrow C) 0 (by decide) bot
  | succ j =>
    apply homotopyCofiber.ext_from_X (arrow C) j (j + 1) rfl _ bot
    change cylinder.inlX C j (j + 1) rfl ≫ (back C).f _ ≫ (forward C).f _ = _
    rw [← assoc, shifted_back, neg_comp, edge_forward, neg_neg, id_f]
    exact (Category.comp_id (cylinder.inlX C j (j + 1) rfl)).symm

/-- **The interval tensor is isomorphic to the cofiber cylinder, with opposite edge sign.**
For a nonnegative chain complex $C$ of modules over a commutative ring, the interval tensor
with $de=v_1-v_0$ is chain isomorphic to the cofiber cylinder of $(1,-1):C\to C\oplus C$.
The isomorphism preserves both endpoint labels and sends the oriented tensor edge to the
negative of the shifted cofiber summand. It is an isomorphism before passing to homotopy.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 2, printed p. 280, for the tensor description of chain homotopy. The comparison
with the cofiber cylinder and its coordinate sign are derived here. -/
def cylinderIso : tensor R C ≅ C.cylinder where
  hom := forward C
  inv := back C
  hom_inv_id := forward_back C
  inv_hom_id := back_forward C

lemma cylinderIso_vertex (v : Bool) : endpoint C v ≫ (cylinderIso C).hom =
    if v then cylinder.ι₁ C else cylinder.ι₀ C := endpoint_forward C v

lemma cylinderIso_edge (n : ℕ) : edge C n ≫ (cylinderIso C).hom.f (n + 1) =
    -cylinder.inlX C n (n + 1) rfl := edge_forward C n

end ChainComplex.IntervalTensor
