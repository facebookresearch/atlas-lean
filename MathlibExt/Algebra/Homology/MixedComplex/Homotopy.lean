/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Tactic.Abel

/-!
# Homotopies compatible with a mixed operator

A mixed homotopy is a homotopy of the underlying chain maps whose degree-one
components anticommute with B. This additional equation cancels the mixed terms
when the homotopy is applied to a differential of the form b + u B.

The constructions below reuse chain homotopies. Symmetry, composition and
whiskering retain the extra equation; no comparison isomorphism is part of the
homotopy data. Object and morphism universes are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {M N P Q : MixedComplex C}

/-- A chain homotopy together with the degree-two cancellation needed for
the mixed differential. -/
@[ext]
structure Homotopy (f g : M ⟶ N) where
  /-- The original homotopy for the differential b. -/
  underlying : _root_.Homotopy f.underlying g.underlying
  /-- The two composites with B cancel, with a plus sign between them. -/
  anticomm : ∀ n : ℕ,
    underlying.hom n (n + 1) ≫ N.B (n + 1) +
      M.B n ≫ underlying.hom (n + 1) (n + 2) = 0

namespace Homotopy

variable {f g k : M ⟶ N}

/-- Equality gives the zero mixed homotopy. -/
def ofEq (e : f = g) : Homotopy f g where
  underlying := _root_.Homotopy.ofEq (congrArg (fun a : M ⟶ N => a.underlying) e)
  anticomm n := by
    change (0 : M.underlying.X n ⟶ N.underlying.X (n + 1)) ≫ N.B (n + 1) +
      M.B n ≫ (0 : M.underlying.X (n + 1) ⟶ N.underlying.X (n + 2)) = 0
    rw [zero_comp, comp_zero, add_zero]

/-- Every mixed map admits its zero self-homotopy. -/
def refl (f : M ⟶ N) : Homotopy f f := ofEq rfl

/-- Negating the original homotopy preserves cancellation with B. -/
def symm (h : Homotopy f g) : Homotopy g f where
  underlying := h.underlying.symm
  anticomm n := by
    change (-h.underlying.hom n (n + 1)) ≫ N.B (n + 1) +
      M.B n ≫ (-h.underlying.hom (n + 1) (n + 2)) = 0
    rw [Preadditive.neg_comp, Preadditive.comp_neg, ← neg_add,
      h.anticomm, neg_zero]

/-- Adding successive homotopies preserves the mixed equation. -/
def trans (h : Homotopy f g) (h' : Homotopy g k) : Homotopy f k where
  underlying := h.underlying.trans h'.underlying
  anticomm n := by
    change (h.underlying.hom n (n + 1) + h'.underlying.hom n (n + 1)) ≫
        N.B (n + 1) +
      M.B n ≫ (h.underlying.hom (n + 1) (n + 2) +
        h'.underlying.hom (n + 1) (n + 2)) = 0
    rw [Preadditive.add_comp, Preadditive.comp_add]
    calc
      _ = (h.underlying.hom n (n + 1) ≫ N.B (n + 1) +
          M.B n ≫ h.underlying.hom (n + 1) (n + 2)) +
        (h'.underlying.hom n (n + 1) ≫ N.B (n + 1) +
          M.B n ≫ h'.underlying.hom (n + 1) (n + 2)) := by abel
      _ = 0 := by rw [h.anticomm, h'.anticomm, add_zero]

/-- The sum of two mixed homotopies retains the actual sum of their endpoints. -/
def add {f₁ g₁ f₂ g₂ : M ⟶ N} (h : Homotopy f₁ g₁) (h' : Homotopy f₂ g₂) :
    Homotopy (f₁ + f₂) (g₁ + g₂) where
  underlying := h.underlying.add h'.underlying
  anticomm n := by
    change (h.underlying.hom n (n + 1) + h'.underlying.hom n (n + 1)) ≫
        N.B (n + 1) +
      M.B n ≫ (h.underlying.hom (n + 1) (n + 2) +
        h'.underlying.hom (n + 1) (n + 2)) = 0
    rw [Preadditive.add_comp, Preadditive.comp_add]
    calc
      _ = (h.underlying.hom n (n + 1) ≫ N.B (n + 1) +
          M.B n ≫ h.underlying.hom (n + 1) (n + 2)) +
        (h'.underlying.hom n (n + 1) ≫ N.B (n + 1) +
          M.B n ≫ h'.underlying.hom (n + 1) (n + 2)) := by abel
      _ = 0 := by rw [h.anticomm, h'.anticomm, add_zero]

/-- Integer multiples preserve the degree-two mixed cancellation. -/
def zsmul (h : Homotopy f g) (a : ℤ) : Homotopy (a • f) (a • g) where
  underlying := h.underlying.smul a
  anticomm n := by
    change (a • h.underlying.hom n (n + 1)) ≫ N.B (n + 1) +
      M.B n ≫ (a • h.underlying.hom (n + 1) (n + 2)) = 0
    rw [Linear.zsmul_comp, Linear.comp_zsmul, ← smul_add,
      h.anticomm, smul_zero]

/-- Precomposition uses the actual commutation square of the mixed map. -/
def compLeft (h : Homotopy f g) (a : P ⟶ M) :
    Homotopy (a ≫ f) (a ≫ g) where
  underlying := h.underlying.compLeft a.underlying
  anticomm n := by
    change (a.underlying.f n ≫ h.underlying.hom n (n + 1)) ≫ N.B (n + 1) +
      P.B n ≫ (a.underlying.f (n + 1) ≫
        h.underlying.hom (n + 1) (n + 2)) = 0
    have ha := congrArg
      (fun z : P.underlying.X n ⟶ M.underlying.X (n + 1) =>
        z ≫ h.underlying.hom (n + 1) (n + 2)) (a.comm_B n)
    simp only [Category.assoc] at ha ⊢
    rw [← ha, ← Preadditive.comp_add, h.anticomm, comp_zero]

/-- Postcomposition retains the same cancellation after the target mixed map. -/
def compRight (h : Homotopy f g) (a : N ⟶ P) :
    Homotopy (f ≫ a) (g ≫ a) where
  underlying := h.underlying.compRight a.underlying
  anticomm n := by
    change (h.underlying.hom n (n + 1) ≫ a.underlying.f (n + 1)) ≫ P.B (n + 1) +
      M.B n ≫ (h.underlying.hom (n + 1) (n + 2) ≫ a.underlying.f (n + 2)) = 0
    have ha := congrArg
      (fun z : N.underlying.X (n + 1) ⟶ P.underlying.X (n + 2) =>
        h.underlying.hom n (n + 1) ≫ z) (a.comm_B (n + 1))
    simp only [Category.assoc] at ha ⊢
    rw [ha, ← Category.assoc, ← Category.assoc,
      ← Preadditive.add_comp, h.anticomm, zero_comp]

/-- Whiskering a homotopy to the identity simplifies the identity composite. -/
def compRightId {f : M ⟶ M} (h : Homotopy f (𝟙 M)) (a : M ⟶ N) :
    Homotopy (f ≫ a) a :=
  (h.compRight a).trans (ofEq (Category.id_comp a))

/-- The corresponding identity simplification for precomposition. -/
def compLeftId {f : N ⟶ N} (h : Homotopy f (𝟙 N)) (a : M ⟶ N) :
    Homotopy (a ≫ f) a :=
  (h.compLeft a).trans (ofEq (Category.comp_id a))

/-- Mixed homotopies are compatible with composition of both endpoints. -/
def comp {f g : M ⟶ N} {a b : N ⟶ P}
    (h : Homotopy f g) (h' : Homotopy a b) :
    Homotopy (f ≫ a) (g ≫ b) :=
  (h.compRight a).trans (h'.compLeft g)

/-- The induced maps on ordinary homology agree because the stored chain
homotopy is an actual homotopy of those maps. -/
theorem homologyMap_eq (h : Homotopy f g) (n : ℕ)
    [M.underlying.HasHomology n] [N.underlying.HasHomology n] :
    HomologicalComplex.homologyMap f.underlying n =
      HomologicalComplex.homologyMap g.underlying n :=
  h.underlying.homologyMap_eq n

end Homotopy

/-- A mixed homotopy equivalence stores mixed maps and both actual mixed
homotopies to the identity. -/
structure HomotopyEquiv (M N : MixedComplex C) where
  /-- The forward mixed map. -/
  hom : M ⟶ N
  /-- The inverse mixed map. -/
  inv : N ⟶ M
  /-- The first inverse law, witnessed by a B-compatible homotopy. -/
  homotopyHomInvId : Homotopy (hom ≫ inv) (𝟙 M)
  /-- The second inverse law, with the same mixed compatibility. -/
  homotopyInvHomId : Homotopy (inv ≫ hom) (𝟙 N)

namespace HomotopyEquiv

/-- The underlying native homotopy equivalence retains the two stored maps. -/
def underlyingEquiv (e : HomotopyEquiv M N) :
    _root_.HomotopyEquiv M.underlying N.underlying where
  hom := e.hom.underlying
  inv := e.inv.underlying
  homotopyHomInvId := e.homotopyHomInvId.underlying
  homotopyInvHomId := e.homotopyInvHomId.underlying

/-- The identity maps give the reflexive mixed equivalence. -/
def refl (M : MixedComplex C) : HomotopyEquiv M M where
  hom := 𝟙 M
  inv := 𝟙 M
  homotopyHomInvId := Homotopy.ofEq (Category.id_comp _)
  homotopyInvHomId := Homotopy.ofEq (Category.id_comp _)

/-- Reversing an equivalence retains its two actual homotopies. -/
def symm (e : HomotopyEquiv M N) : HomotopyEquiv N M where
  hom := e.inv
  inv := e.hom
  homotopyHomInvId := e.homotopyInvHomId
  homotopyInvHomId := e.homotopyHomInvId

/-- Composition is earned by whiskering and composing the original mixed homotopies. -/
def trans (e : HomotopyEquiv M N) (e' : HomotopyEquiv N P) :
    HomotopyEquiv M P where
  hom := e.hom ≫ e'.hom
  inv := e'.inv ≫ e.inv
  homotopyHomInvId := by
    simpa only [Category.assoc] using
      ((e'.homotopyHomInvId.compRightId e.inv).compLeft e.hom).trans e.homotopyHomInvId
  homotopyInvHomId := by
    simpa only [Category.assoc] using
      ((e.homotopyInvHomId.compRightId e'.hom).compLeft e'.inv).trans
        e'.homotopyInvHomId

/-- The ordinary homology comparison uses the native homotopy-equivalence
construction; its forward map is induced by the stored mixed map. -/
def toHomologyIso (e : HomotopyEquiv M N) (n : ℕ)
    [M.underlying.HasHomology n] [N.underlying.HasHomology n] :
    M.underlying.homology n ≅ N.underlying.homology n :=
  e.underlyingEquiv.toHomologyIso n

@[simp]
theorem toHomologyIso_hom (e : HomotopyEquiv M N) (n : ℕ)
    [M.underlying.HasHomology n] [N.underlying.HasHomology n] :
    (e.toHomologyIso n).hom = HomologicalComplex.homologyMap e.hom.underlying n :=
  rfl

@[simp]
theorem toHomologyIso_inv (e : HomotopyEquiv M N) (n : ℕ)
    [M.underlying.HasHomology n] [N.underlying.HasHomology n] :
    (e.toHomologyIso n).inv = HomologicalComplex.homologyMap e.inv.underlying n :=
  rfl

end HomotopyEquiv

end MixedComplex
