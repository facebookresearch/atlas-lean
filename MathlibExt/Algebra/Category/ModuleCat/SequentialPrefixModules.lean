/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Category.ModuleCat.SequentialElementLimits
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# The literal finite-prefix module tower and its split bonds

The stage n is the original module of n+1 coordinates. Every actual
inverse-sequence arrow restricts the original coordinates. Zero padding
is an explicit linear section of each adjacent restriction.

The full coordinate module has its original finite-prefix projections as
a native limit cone. Its actual degree coordinates earn the limit
property and comparison with the chosen limit, without assuming a prefix
or inverse-limit chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace ModuleCat.SequentialPrefixModules

universe u

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

abbrev stage (n : ℕ) : ModuleCat.{u} R := ModuleCat.of R (Fin (n + 1) → M)

def restrict {n m : ℕ} (h : m ≤ n) : stage M n ⟶ stage M m := ModuleCat.ofHom
  { toFun := fun x i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def tower : ℕᵒᵖ ⥤ ModuleCat.{u} R where
  obj n := stage M (unop n)
  map f := restrict M (leOfHom f.unop)
  map_id n := by ext x i; rfl
  map_comp f g := by ext x i; rfl

def step (n : ℕ) : op (n + 1) ⟶ op n := (homOfLE (Nat.le_succ n)).op

/-- Original zero padding, with zero only at the new last coordinate. -/
def section_ (n : ℕ) : stage M n ⟶ stage M (n + 1) := ModuleCat.ofHom
  { toFun := fun x i => if h : i.val < n + 1 then x ⟨i.val, h⟩ else 0
    map_add' x y := by funext i; split_ifs <;> simp
    map_smul' r x := by funext i; split_ifs <;> simp }

@[reassoc]
theorem section_step (n : ℕ) : section_ M n ≫ (tower M).map (step n) = 𝟙 _ := by
  ext x i
  change (if h : i.val < n + 1 then x ⟨i.val, h⟩ else 0) = x i
  rw [dif_pos i.isLt]

def prefix (n : ℕ) : ModuleCat.of R (ℕ → M) ⟶ stage M n := ModuleCat.ofHom
  { toFun := fun x i => x i.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def cone : Cone (tower M) where
  pt := ModuleCat.of R (ℕ → M)
  π :=
    { app n := prefix M (unop n)
      naturality n m f := by ext x i; rfl }

/-- Read the original coordinate i at the original stage i. -/
def coordinate (s : Cone (tower M)) (i : ℕ) :
    s.pt ⟶ ModuleCat.of R M :=
  s.π.app (op i) ≫ ModuleCat.ofHom (LinearMap.proj (Fin.last i))

def coneIsLimit : IsLimit (cone M) where
  lift s := ModuleCat.ofHom
    { toFun := fun x i => (coordinate M s i).hom x
      map_add' x y := by funext i; exact map_add _ _ _
      map_smul' r x := by funext i; exact map_smul _ _ _ }
  fac s n := by
    ext x i
    let f : n ⟶ op i.val := (homOfLE (Nat.le_of_lt_succ i.isLt)).op
    have hs := congrArg (fun g => g.hom x (Fin.last i.val)) (s.w f)
    change (s.π.app (op i.val)).hom x (Fin.last i.val) = (s.π.app n).hom x i
    exact hs.symm
  uniq s f h := by
    ext x i
    have hi := congrArg (fun g => g.hom x (Fin.last i)) (h (op i))
    exact hi

/-- The chosen limit is identified by this actual native limit cone. -/
def limitIso : limit (tower M) ≅ ModuleCat.of R (ℕ → M) :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (coneIsLimit M)

@[reassoc]
theorem limitIso_projection (n : ℕ) :
    (limitIso M).hom ≫ prefix M n = limit.π (tower M) (op n) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (coneIsLimit M) (op n)

end ModuleCat.SequentialPrefixModules
