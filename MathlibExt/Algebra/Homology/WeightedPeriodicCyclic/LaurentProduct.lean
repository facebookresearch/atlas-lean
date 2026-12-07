/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Bounded-below Laurent product coefficients

The Laurent module consists of integer-indexed coefficients with a lower
bound on their support. Each fixed lower bound retains the full product
tail to the right. The ambient bilateral product is only an indexing
space; a coefficient family nonzero at arbitrarily negative exponents
does not belong to the Laurent module.

The actual zero-extension stages form a direct system. The Laurent
module, with its original coefficient maps, is its native colimit. The
lift is defined on a chosen lower bound and proved independent of that
choice using the common larger bound. No homology outcome is involved.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentProduct

variable {R : Type u} [CommRing R] (A : ℤ → ModuleCat.{u} R)

/-- The actual lower-support condition; the positive product tail remains unrestricted. -/
def Supported (x : ∀ j : ℤ, A j) (k : ℕ) : Prop := ∀ j : ℤ, j < -(k : ℤ) → x j = 0

/-- The bounded-below Laurent coefficients form a submodule of the ambient indexing product. -/
def boundedBelow : Submodule R (∀ j : ℤ, A j) where
  carrier := {x | ∃ k : ℕ, Supported A x k}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨max k l, ?_⟩
    intro j hj
    have hk' : j < -(k : ℤ) := by have := Nat.le_max_left k l; omega
    have hl' : j < -(l : ℤ) := by have := Nat.le_max_right k l; omega
    simp only [Pi.add_apply, hk j hk', hl j hl', add_zero]
  smul_mem' := by
    rintro r x ⟨k, hk⟩
    exact ⟨k, fun j hj => by simp only [Pi.smul_apply, hk j hj, smul_zero]⟩

/-- The actual Laurent module, with bounded negative powers and an infinite positive product tail. -/
def laurent : ModuleCat.{u} R := ModuleCat.of R (boundedBelow A)

/-- A fixed lower-bound stage is the actual product over the retained integer exponents. -/
def stage (k : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (∀ j : {j : ℤ // -(k : ℤ) ≤ j}, A j.val)

/-- Increasing the permitted negative tail extends the actual old stage by zeros. -/
def extend {k l : ℕ} (h : k ≤ l) : stage A k ⟶ stage A l := ModuleCat.ofHom
  { toFun x j := if hj : -(k : ℤ) ≤ j.val then x ⟨j.val, hj⟩ else 0
    map_add' := by intro x y; funext j; by_cases hj : -(k : ℤ) ≤ j.val <;> simp [hj]
    map_smul' := by intro r x; funext j; by_cases hj : -(k : ℤ) ≤ j.val <;> simp [hj] }

/-- The fixed-bound product stage has its original zero-extension map into Laurent coefficients. -/
def embed (k : ℕ) : stage A k ⟶ laurent A := ModuleCat.ofHom
  { toFun x := ⟨fun j => if hj : -(k : ℤ) ≤ j then x ⟨j, hj⟩ else 0,
      ⟨k, fun j hj => by simp [show ¬ -(k : ℤ) ≤ j by omega]⟩⟩
    map_add' := by intro x y; apply Subtype.ext; funext j; by_cases hj : -(k : ℤ) ≤ j <;> simp [hj]
    map_smul' := by intro r x; apply Subtype.ext; funext j; by_cases hj : -(k : ℤ) ≤ j <;> simp [hj] }

/-- A fixed-bound stage embedding is injective on its actual retained coefficients. -/
instance embed_mono (k : ℕ) : Mono (embed A k) := by
  rw [ModuleCat.mono_iff_injective]
  intro x y hxy
  funext j
  have h := congrArg (fun z : laurent A => z.val j.val) hxy
  simpa [embed, j.property] using h

/-- Every stage embedding has its stated genuine lower-support bound. -/
theorem embed_supported (k : ℕ) (x : stage A k) : Supported A (embed A k x).val k := by
  intro j hj
  simp [embed, show ¬ -(k : ℤ) ≤ j by omega]

/-- Original stage embeddings commute with increasing the permitted finite negative tail. -/
@[reassoc]
theorem extend_embed {k l : ℕ} (h : k ≤ l) : extend A h ≫ embed A l = embed A k := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  funext j
  by_cases hjk : -(k : ℤ) ≤ j
  · have hjl : -(l : ℤ) ≤ j := by omega
    simp [extend, embed, hjk, hjl]
  · by_cases hjl : -(l : ℤ) ≤ j <;> simp [extend, embed, hjk, hjl]

/-- The actual lower-bound stages and zero-extension maps form a direct system. -/
def system : ℕ ⥤ ModuleCat.{u} R where
  obj k := stage A k
  map f := extend A (leOfHom f)
  map_id k := by
    apply ModuleCat.hom_ext
    intro x
    funext j
    simp [extend, j.property]
  map_comp {k l m} f g := by
    apply ModuleCat.hom_ext
    intro x
    funext j
    have hkl := leOfHom f
    have hlm := leOfHom g
    by_cases hjk : -(k : ℤ) ≤ j.val
    · have hjl : -(l : ℤ) ≤ j.val := by omega
      simp [extend, hjk, hjl]
    · by_cases hjl : -(l : ℤ) ≤ j.val <;> simp [extend, hjk, hjl]

/-- The actual Laurent stage embeddings give their native cocone. -/
def cocone : Cocone (system A) where
  pt := laurent A
  ι :=
    { app k := embed A k
      naturality k l f := by
        change extend A (leOfHom f) ≫ embed A l = embed A k ≫ 𝟙 _
        rw [extend_embed, Category.comp_id] }

/-- Any valid lower-support bound is also valid at a larger finite negative tail. -/
theorem supported_mono {x : ∀ j : ℤ, A j} {k l : ℕ} (hk : Supported A x k) (h : k ≤ l) :
    Supported A x l := fun j hj => hk j (by omega)

/-- Restrict an actual Laurent coefficient vector to a chosen fixed-bound product. -/
def representative (x : laurent A) (k : ℕ) : stage A k := fun j => x.val j.val

/-- A valid lower bound recovers the actual Laurent vector under its original stage embedding. -/
theorem embed_representative (x : laurent A) (k : ℕ) (hk : Supported A x.val k) :
    embed A k (representative A x k) = x := by
  apply Subtype.ext
  funext j
  by_cases hj : -(k : ℤ) ≤ j
  · simp [embed, representative, hj]
  · simp [embed, representative, hj, hk j (by omega)]

/-- Increasing a valid lower bound preserves the same original representative coefficients. -/
theorem extend_representative (x : laurent A) {k l : ℕ}
    (hk : Supported A x.val k) (hkl : k ≤ l) :
    extend A hkl (representative A x k) = representative A x l := by
  funext j
  by_cases hj : -(k : ℤ) ≤ j.val
  · simp [extend, representative, hj]
  · simp [extend, representative, hj, hk j.val (by omega)]

/-- A chosen bound belongs to the actual Laurent support predicate. -/
def bound (x : laurent A) : ℕ := Classical.choose x.property

/-- The selected bound has the actual coefficient vanishing property. -/
theorem bound_supported (x : laurent A) : Supported A x.val (bound A x) := Classical.choose_spec x.property

/-- Every compatible cocone reads a representative consistently after increasing its valid lower bound. -/
theorem cocone_value (s : Cocone (system A)) (x : laurent A) {k l : ℕ}
    (hk : Supported A x.val k) (hkl : k ≤ l) :
    s.ι.app l (representative A x l) = s.ι.app k (representative A x k) := by
  have hc := s.ι.naturality (homOfLE hkl)
  simp only [Functor.const_obj_map, Category.comp_id] at hc
  have h := ConcreteCategory.congr_hom hc (representative A x k)
  change s.ι.app l (extend A hkl (representative A x k)) =
    s.ι.app k (representative A x k) at h
  simpa only [extend_representative A x hk hkl] using h

/-- Read Laurent coefficients in a compatible cocone at the selected genuine lower bound. -/
def value (s : Cocone (system A)) (x : laurent A) : s.pt :=
  s.ι.app (bound A x) (representative A x (bound A x))

/-- The cocone value is independent of the choice of a genuine support bound. -/
theorem value_of_supported (s : Cocone (system A)) (x : laurent A) (k : ℕ)
    (hk : Supported A x.val k) : value A s x = s.ι.app k (representative A x k) := by
  let l := max (bound A x) k
  have h₁ := cocone_value A s x (bound_supported A x) (Nat.le_max_left (bound A x) k)
  have h₂ := cocone_value A s x hk (Nat.le_max_right (bound A x) k)
  exact h₁.symm.trans h₂

/-- The compatible cocone lift is an actual linear map on Laurent coefficients. -/
def desc (s : Cocone (system A)) : laurent A ⟶ s.pt := ModuleCat.ofHom
  { toFun := value A s
    map_add' := by
      intro x y
      let k := max (bound A x) (bound A y)
      have hx : Supported A x.val k := supported_mono A (bound_supported A x) (Nat.le_max_left _ _)
      have hy : Supported A y.val k := supported_mono A (bound_supported A y) (Nat.le_max_right _ _)
      have hxy : Supported A (x + y).val k := by
        intro j hj
        simp only [Submodule.coe_add, Pi.add_apply, hx j hj, hy j hj, add_zero]
      rw [value_of_supported A s (x + y) k hxy,
        value_of_supported A s x k hx, value_of_supported A s y k hy]
      exact map_add (s.ι.app k) _ _
    map_smul' := by
      intro r x
      let k := bound A x
      have hx := bound_supported A x
      have hrx : Supported A (r • x).val k := by
        intro j hj
        simp only [Submodule.coe_smul, Pi.smul_apply, hx j hj, smul_zero]
      rw [value_of_supported A s (r • x) k hrx, value_of_supported A s x k hx]
      exact map_smul (s.ι.app k) _ _ }

/-- The actual Laurent embeddings recover every cocone component under the constructed lift. -/
@[reassoc]
theorem embed_desc (s : Cocone (system A)) (k : ℕ) : embed A k ≫ desc A s = s.ι.app k := by
  apply ModuleCat.hom_ext
  intro x
  change value A s (embed A k x) = s.ι.app k x
  rw [value_of_supported A s _ k (embed_supported A k x)]
  congr 1
  funext j
  simp [representative, embed, j.property]

/-- Bounded-below Laurent coefficients are the native colimit of their actual fixed-bound products. -/
def isColimit : IsColimit (cocone A) where
  desc s := desc A s
  fac s k := embed_desc A s k
  uniq s m hm := by
    apply ModuleCat.hom_ext
    intro x
    have h := ConcreteCategory.congr_hom (hm (bound A x)) (representative A x (bound A x))
    change m (embed A (bound A x) (representative A x (bound A x))) =
      s.ι.app (bound A x) (representative A x (bound A x)) at h
    simpa only [embed_representative A x _ (bound_supported A x)] using h

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentProduct
