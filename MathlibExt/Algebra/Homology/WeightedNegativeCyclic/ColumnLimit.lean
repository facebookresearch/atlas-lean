/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTower

/-!
# The actual product limit of finite negative columns

A compatible cone to the finite-column tower determines its i-th product
coordinate at width i+1. Finite compatibility recovers every other prefix.
The differential commutes with this reconstruction because it commutes with
each finite projection, and those projections jointly detect equality.

This constructs the native limiting cone and the strict cochain isomorphism
from the supplied negative product model to the ordinary limit of its actual
finite truncations. No Milnor sequence or homology-limit isomorphism is
assumed. Coefficient maps agree with the same native limit maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTower

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnLimit

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
    (M : NegativeCyclicModel G p)

/-- Reconstruct the actual i-th product coordinate from the width-(i+1) component of a cone. -/
def assemble (s : Cone (tower M)) (n : ℤ) :
    s.pt.X n ⟶ GradedMixedCochainModels.term G p n := ModuleCat.ofHom
  { toFun x i := ((s.π.app (op (i + 1))).f n x) ⟨i, Nat.lt_succ_self i⟩
    map_add' := by intro x y; funext i; exact map_add _ _ _
    map_smul' := by intro r x; funext i; exact map_smul _ _ _ }

/-- Actual cone compatibility recovers every finite prefix of the assembled product. -/
@[reassoc]
theorem assemble_restrict (s : Cone (tower M)) (n : ℤ) (k : ℕ) :
    assemble M s n ≫ restrict G p n k = (s.π.app (op k)).f n := by
  apply ModuleCat.hom_ext
  ext x i
  have hi : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
  let a : op k ⟶ op (i.val + 1) := (homOfLE hi).op
  have hc' := s.π.naturality a
  simp only [Functor.const_obj_map, Category.id_comp] at hc'
  have hc := congrArg (fun f => f.f n) hc'
  change (s.π.app (op (i.val + 1))).f n =
    (s.π.app (op k)).f n ≫ cut G p n hi at hc
  have hv := ConcreteCategory.congr_hom hc x
  exact congrArg (fun z => z ⟨i.val, Nat.lt_succ_self i.val⟩) hv

/-- The compatible product reconstruction is an actual cochain map into the supplied full model. -/
def lift (s : Cone (tower M)) : s.pt ⟶ M.complex :=
  CochainComplex.ofHom (fun n => assemble M s n ≫ (M.termIso n).inv) (fun n => by
    apply (cancel_mono (M.termIso (n + 1)).hom).1
    change (assemble M s n ≫ (M.termIso n).inv) ≫ M.complex.d n (n + 1) ≫
        (M.termIso (n + 1)).hom =
      s.pt.d n (n + 1) ≫ (assemble M s (n + 1) ≫ (M.termIso (n + 1)).inv) ≫
        (M.termIso (n + 1)).hom
    simp only [Category.assoc, M.differential_eq,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    apply restrict_hom_ext G p (n + 1)
    intro k
    rw [Category.assoc, differential_restrict, ← Category.assoc, assemble_restrict,
      Category.assoc, assemble_restrict]
    simpa only [FiniteColumns.complex, CochainComplex.of_d] using
      (s.π.app (op k)).comm n (n + 1))

/-- The cochain reconstruction retains every actual finite-column cone map. -/
@[reassoc]
theorem lift_projection (s : Cone (tower M)) (k : ℕ) :
    lift M s ≫ projection M k = s.π.app (op k) := by
  apply HomologicalComplex.hom_ext
  intro n
  change (assemble M s n ≫ (M.termIso n).inv) ≫
      ((M.termIso n).hom ≫ restrict G p n k) = (s.π.app (op k)).f n
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact assemble_restrict M s n k

/-- The actual full negative product complex is the native limit cone of its finite columns. -/
def isLimit : IsLimit (projectionCone M) where
  lift s := lift M s
  fac s k := lift_projection M s k.unop
  uniq s m hm := by
    apply projection_hom_ext M
    intro k
    exact (hm (op k)).trans (lift_projection M s k).symm

/-- The supplied full product model is strictly isomorphic to the ordinary cochain limit of finite columns. -/
def productLimitIso : M.complex ≅ limit (tower M) :=
  (isLimit M).conePointUniqueUpToIso (limit.isLimit (tower M))

/-- The actual strict limit comparison has the original finite-column projections. -/
@[reassoc (attr := simp)]
theorem productLimitIso_hom_π (k : ℕᵒᵖ) :
    (productLimitIso M).hom ≫ limit.π (tower M) k = projection M k.unop :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

/-- The inverse comparison retains the actual limiting finite-coordinate maps. -/
@[reassoc (attr := simp)]
theorem productLimitIso_inv_projection (k : ℕᵒᵖ) :
    (productLimitIso M).inv ≫ projection M k.unop = limit.π (tower M) k :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ _

/-- A compatible map to all finite columns is exactly the actual assembled cochain map. -/
theorem lift_unique (s : Cone (tower M)) (g : s.pt ⟶ M.complex)
    (h : ∀ k : ℕ, g ≫ projection M k = s.π.app (op k)) : g = lift M s :=
  (isLimit M).uniq s g (fun k => h k.unop)

/-- Reconstruction of the original full-product projection cone is the identity map. -/
@[simp]
theorem lift_projectionCone : lift M (projectionCone M) = 𝟙 M.complex := by
  apply projection_hom_ext M
  intro k
  simp only [lift_projection, projectionCone_π, Category.id_comp]

/-- Read the literal i-th closing coordinate from the ordinary cochain limit. -/
def coordinate (n : ℤ) (i : ℕ) :
    (limit (tower M)).X n ⟶ (G.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ)) :=
  (limit.π (tower M) (op (i + 1))).f n ≫
    ModuleCat.ofHom (LinearMap.proj ⟨i, Nat.lt_succ_self i⟩)

/-- The proved strict limit comparison has the original product value at every closing index. -/
@[reassoc]
theorem productLimitIso_coordinate (n : ℤ) (i : ℕ) :
    (productLimitIso M).hom.f n ≫ coordinate M n i =
      (M.termIso n).hom ≫ ModuleCat.ofHom (LinearMap.proj i) := by
  apply ModuleCat.hom_ext
  ext x
  have h := congrArg (fun f => f.f n) (productLimitIso_hom_π M (op (i + 1)))
  exact congrArg (fun y => y ⟨i, Nat.lt_succ_self i⟩) (ConcreteCategory.congr_hom h x)

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
    (f : MixedMap G H) (g : M.complex ⟶ N.complex)
    (hg : IsNegativeCyclicMap f p M N g)

/-- The original coefficient tower map induces the native ordinary limit map. -/
def coefficientLimitMap : limit (tower M) ⟶ limit (tower N) :=
  lim.map (ColumnTower.map M N f g hg)

/-- The native coefficient limit map has the actual finite coefficient components. -/
@[reassoc]
theorem coefficientLimitMap_π (k : ℕᵒᵖ) :
    coefficientLimitMap M N f g hg ≫ limit.π (tower N) k =
      limit.π (tower M) k ≫ (ColumnTower.map M N f g hg).app k := by
  exact limMap_π _ _

/-- Native coefficient limit maps retain the original weight-and-degree coordinate maps. -/
@[reassoc]
theorem coefficientLimitMap_coordinate (n : ℤ) (i : ℕ) :
    (coefficientLimitMap M N f g hg).f n ≫ coordinate N n i =
      coordinate M n i ≫ (f.map (p + (i : ℤ))).f (n - 2 * (i : ℤ)) := by
  apply ModuleCat.hom_ext
  ext x
  have h := congrArg (fun f => f.f n) (coefficientLimitMap_π M N f g hg (op (i + 1)))
  exact congrArg (fun y => y ⟨i, Nat.lt_succ_self i⟩) (ConcreteCategory.congr_hom h x)

/-- The actual full-model coefficient map agrees with the ordinary limit map under the proved comparison. -/
@[reassoc]
theorem productLimitIso_naturality :
    (productLimitIso M).hom ≫ coefficientLimitMap M N f g hg =
      g ≫ (productLimitIso N).hom := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, coefficientLimitMap_π, ← Category.assoc, productLimitIso_hom_π,
    Category.assoc, productLimitIso_hom_π]
  exact ColumnTower.projection_map M N f g hg k

/-- The inverse strict comparison preserves the same actual coefficient map. -/
@[reassoc]
theorem productLimitIso_inv_naturality :
    coefficientLimitMap M N f g hg ≫ (productLimitIso N).inv =
      (productLimitIso M).inv ≫ g := by
  apply (cancel_epi (productLimitIso M).hom).1
  rw [← Category.assoc, productLimitIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnLimit
