/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Substructures

/-!
# Preservation of implications between term equations

A quasi-identity is read here as a universally quantified implication from a finite list
of equations between terms to another equation. Such an implication can be checked by
homomorphisms that jointly separate points. In particular, it passes to substructures.
The premise-free case also passes to surjective images, but the general case does not.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v a w w' i

variable {L : Language.{u, v}} {Var : Type a}

/-- Every assignment that realizes all premise equations also realizes the conclusion. -/
def ModelsTermImplication (A : Type w) [L.Structure A]
    (premises : List (L.Term Var × L.Term Var)) (s t : L.Term Var) : Prop :=
  ∀ x : Var → A, (∀ e ∈ premises, e.1.realize x = e.2.realize x) → s.realize x = t.realize x

variable {premises : List (L.Term Var × L.Term Var)} {s t : L.Term Var}
variable {A : Type w} [L.Structure A]

/-- If a family of homomorphisms separates points, it reflects implications that hold in
all of its target structures. Individual homomorphisms need not be injective. -/
theorem ModelsTermImplication.of_separating_homs {I : Type i} {B : I → Type w'}
    [∀ j, L.Structure (B j)] (f : ∀ j, A →[L] B j)
    (separates : ∀ {x y : A}, (∀ j, f j x = f j y) → x = y)
    (holds : ∀ j, ModelsTermImplication (B j) premises s t) :
    ModelsTermImplication A premises s t := by
  intro x hx
  apply separates
  intro j
  have himage : s.realize (f j ∘ x) = t.realize (f j ∘ x) :=
    holds j (f j ∘ x) fun e he =>
      (HomClass.realize_term (f j)).trans
        ((congrArg (f j) (hx e he)).trans (HomClass.realize_term (f j)).symm)
  exact (HomClass.realize_term (f j)).symm.trans
    (himage.trans (HomClass.realize_term (f j)))

/-- An injective homomorphism reflects a term implication from its target. -/
theorem ModelsTermImplication.of_injective_hom {B : Type w'} [L.Structure B]
    (f : A →[L] B) (hf : Function.Injective f) (h : ModelsTermImplication B premises s t) :
    ModelsTermImplication A premises s t :=
  of_separating_homs (I := Unit) (B := fun _ => B) (fun _ => f)
    (fun he => hf (he ())) (fun _ => h)

/-- Substructures inherit implications between term equations. -/
theorem ModelsTermImplication.of_substructure (S : L.Substructure A)
    (h : ModelsTermImplication A premises s t) : ModelsTermImplication (↥S) premises s t :=
  of_injective_hom S.subtype.toHom S.subtype.injective h

/-- Without premises, every target assignment lifts along a surjective homomorphism, so
the universally quantified conclusion descends to the target. -/
theorem ModelsTermImplication.empty_of_surjective_hom {B : Type w'} [L.Structure B]
    (f : A →[L] B) (hf : Function.Surjective f) (h : ModelsTermImplication A [] s t) :
    ModelsTermImplication B [] s t := by
  intro x _
  let y : Var → A := fun j => (hf (x j)).choose
  have hy : f ∘ y = x := funext fun j => (hf (x j)).choose_spec
  have hconcl := h y (by intro e he; exact (List.not_mem_nil he).elim)
  rw [← hy]
  exact (HomClass.realize_term f).trans
    ((congrArg f hconcl).trans (HomClass.realize_term f).symm)

end FirstOrder.Language
