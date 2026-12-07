/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

/-!
# Actual localized negative stages and their periodic colimit

The stage with lower bound -k contains the genuine full product of all
remaining exponents. The original mixed differential preserves that
bound. Increasing k is actual lower-bound zero extension, which is a
chain map. The bounded Laurent complex is its native cochain colimit,
proved degreewise from the coefficient universal property.

These maps extend the allowed finite negative tail. They are distinct
from zero extension at an upper negative-column cut, which can fail to
commute with the mixed differential.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LocalizedStages

variable {R : Type u} [CommRing R] {G : GradedMixed R}
    (M : ∀ q : ℤ, NegativeCyclicModel G q) (p : ℤ)

/-- The fixed lower-bound stage differential is the original Laurent row on every retained exponent. -/
def differential (n : ℤ) (k : ℕ) :
    LaurentProduct.stage (factors G p n) k ⟶ LaurentProduct.stage (factors G p (n + 1)) k :=
  ModuleCat.ofHom
    { toFun x j := ambient G p n (LaurentProduct.embed (factors G p n) k x).val j.val
      map_add' := by intro x y; funext j; simp only [map_add, Submodule.coe_add, Pi.add_apply]
      map_smul' := by intro r x; funext j; simp only [map_smul, Submodule.coe_smul, Pi.smul_apply] }

/-- The actual lower-bound inclusion commutes with the original periodic differential. -/
@[reassoc]
theorem differential_embed (n : ℤ) (k : ℕ) :
    differential p n k ≫ LaurentProduct.embed (factors G p (n + 1)) k =
      LaurentProduct.embed (factors G p n) k ≫ LaurentDifferential.differential G p n := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  funext j
  by_cases hj : -(k : ℤ) ≤ j
  · simp [differential, LaurentProduct.embed, LaurentDifferential.differential, hj]
  · have hx := ambient_supported G p n (LaurentProduct.embed_supported (factors G p n) k x)
    simp [differential, LaurentProduct.embed, LaurentDifferential.differential,
      hj, hx j (by omega)]

/-- Every fixed-bound localized stage has an earned differential square. -/
theorem differential_square (n : ℤ) (k : ℕ) :
    differential p n k ≫ differential p (n + 1) k = 0 := by
  apply (cancel_mono (LaurentProduct.embed (factors G p (n + 1 + 1)) k)).1
  rw [Category.assoc, differential_embed, ← Category.assoc, differential_embed,
    Category.assoc, LaurentDifferential.differential_square M, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

/-- The actual cochain stage allows the fixed finite negative tail and the complete positive tail. -/
def stage (k : ℕ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => LaurentProduct.stage (factors G p n) k)
    (fun n => differential p n k) (fun n => differential_square M p n k)

/-- A localized stage has its actual original inclusion into the periodic complex. -/
def embedding (k : ℕ) : stage M p k ⟶ LaurentDifferential.complex M p :=
  CochainComplex.ofHom (fun n => LaurentProduct.embed (factors G p n) k) (fun n => by
    simp only [stage, LaurentDifferential.complex, CochainComplex.of_d]
    exact (differential_embed p n k).symm)

/-- Every localized negative-stage inclusion is degreewise monic. -/
instance embedding_f_mono (k : ℕ) (n : ℤ) : Mono ((embedding M p k).f n) := by
  change Mono (LaurentProduct.embed (factors G p n) k)
  infer_instance

/-- Increasing the allowed finite negative tail gives its actual cochain extension map. -/
def extend {k l : ℕ} (h : k ≤ l) : stage M p k ⟶ stage M p l :=
  CochainComplex.ofHom (fun n => LaurentProduct.extend (factors G p n) h) (fun n => by
    apply (cancel_mono (LaurentProduct.embed (factors G p (n + 1)) l)).1
    simp only [stage, CochainComplex.of_d]
    rw [Category.assoc, differential_embed, ← Category.assoc, LaurentProduct.extend_embed,
      ← differential_embed, Category.assoc, LaurentProduct.extend_embed])

/-- The original lower-bound extension maps retain the actual periodic embeddings. -/
@[reassoc]
theorem extend_embedding {k l : ℕ} (h : k ≤ l) :
    extend M p h ≫ embedding M p l = embedding M p k := by
  apply HomologicalComplex.hom_ext
  intro n
  exact LaurentProduct.extend_embed (factors G p n) h

/-- The actual cochain stages form the direct system of localized negative tails. -/
def system : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj k := stage M p k
  map f := extend M p (leOfHom f)
  map_id k := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (LaurentProduct.system (factors G p n)).map_id k
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (LaurentProduct.system (factors G p n)).map_comp f g

/-- The actual localized negative inclusions give a periodic cocone. -/
def cocone : Cocone (system M p) where
  pt := LaurentDifferential.complex M p
  ι :=
    { app k := embedding M p k
      naturality k l f := by
        change extend M p (leOfHom f) ≫ embedding M p l = embedding M p k ≫ 𝟙 _
        rw [extend_embedding, Category.comp_id] }

/-- An actual cochain cocone supplies its original coefficient cocone in each degree. -/
def degreeCocone (s : Cocone (system M p)) (n : ℤ) :
    Cocone (LaurentProduct.system (factors G p n)) where
  pt := s.pt.X n
  ι :=
    { app k := (s.ι.app k).f n
      naturality k l f := by
        have h := congrArg (fun g => g.f n) (s.ι.naturality f)
        simpa only [Functor.const_obj_map, Category.comp_id, HomologicalComplex.comp_f] using h }

/-- The actual Laurent coefficient lifts assemble into a genuine periodic cochain cocone lift. -/
def desc (s : Cocone (system M p)) : LaurentDifferential.complex M p ⟶ s.pt :=
  CochainComplex.ofHom (fun n => LaurentProduct.desc (factors G p n) (degreeCocone M p s n)) (fun n => by
    simp only [LaurentDifferential.complex, CochainComplex.of_d]
    apply (LaurentProduct.isColimit (factors G p n)).hom_ext
    intro k
    change LaurentProduct.embed (factors G p n) k ≫
        (LaurentProduct.desc (factors G p n) (degreeCocone M p s n) ≫ s.pt.d n (n + 1)) =
      LaurentProduct.embed (factors G p n) k ≫
        (LaurentDifferential.differential G p n ≫
          LaurentProduct.desc (factors G p (n + 1)) (degreeCocone M p s (n + 1)))
    rw [← Category.assoc, LaurentProduct.embed_desc, ← Category.assoc,
      ← differential_embed, Category.assoc, LaurentProduct.embed_desc]
    simpa only [stage, CochainComplex.of_d] using (s.ι.app k).comm n (n + 1))

/-- The constructed periodic cochain lift retains every original localized negative-stage map. -/
@[reassoc]
theorem embedding_desc (s : Cocone (system M p)) (k : ℕ) :
    embedding M p k ≫ desc M p s = s.ι.app k := by
  apply HomologicalComplex.hom_ext
  intro n
  exact LaurentProduct.embed_desc (factors G p n) (degreeCocone M p s n) k

/-- The genuine bounded-Laurent periodic complex is the native cochain colimit of localized stages. -/
def isColimit : IsColimit (cocone M p) where
  desc s := desc M p s
  fac s k := embedding_desc M p s k
  uniq s m hm := by
    apply HomologicalComplex.hom_ext
    intro n
    apply (LaurentProduct.isColimit (factors G p n)).hom_ext
    intro k
    have h := congrArg (fun f => f.f n) (hm k)
    rw [LaurentProduct.embed_desc (factors G p n) (degreeCocone M p s n) k]
    exact h

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LocalizedStages
