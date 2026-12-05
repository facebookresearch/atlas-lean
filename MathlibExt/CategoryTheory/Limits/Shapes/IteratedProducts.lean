/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Projection and coherence interfaces for iterated products

For `I : Type`, `K : I → Type` and `X : (i : I) → K i → C`, Mathlib's `piPiIso K X` is

`(∏ᶜ fun i => ∏ᶜ X i) ≅ (∏ᶜ fun p : Σ i, K i => X p.1 p.2)`.

It requires the inner products and their outer product. Mathlib derives existence of the flat
sigma-indexed product from these assumptions. `HasProduct` expresses existence in `Prop`;
its instance proof does not carry an independent choice of product data. Consequently, an
explicit proof of flat-product existence gives the same product and canonical comparison.

The `piPiIso_inv_π`, `piPiIso_inv_π_π` and `piPiIso_hom_π` lemmas describe the canonical maps
by their projections. `piPiIso_inv_assoc` gives three-level coherence, while
`piPiIso_inv_map'` and `piPiIso_hom_map'` give naturality for arbitrary outer and fiber
reindexing maps and component morphisms. `piPiIso_inv_naturality` characterizes naturality
for comparison maps with the specified projection equations. The projection and naturality
results infer the flat products from the inner and outer products and allow empty fibers.
Three-level coherence lists the products in both regroupings explicitly.

For compatibility, `chosenPiPiHom`, `chosenPiPiInv` and `chosenPiPiIso` retain explicit inner,
outer and flat `HasProduct` assumptions. They directly return `(piPiIso K X).inv`,
`(piPiIso K X).hom` and `(piPiIso K X).symm`, respectively. Their projection, associativity
and naturality lemmas forward to the canonical interfaces.

The named helper `productUniqueIso_hom_π` expresses `productUniqueIso` using any index of a
unique index type, including the necessary equality transport to the default index.
-/

@[expose] public section

namespace CategoryTheory.Limits

universe w₁ w₂ w₃ v u
universe w₁' w₂'

variable {C : Type u} [Category.{v} C]

noncomputable section

/-- The forward map from a product over a unique index type, expressed using any projection. -/
@[reassoc]
theorem productUniqueIso_hom_π {β : Type w₁} [Unique β] (f : β → C) (b : β) :
    (productUniqueIso f).hom =
      Pi.π f b ≫ eqToHom (congrArg f (Subsingleton.allEq b default)) := by
  obtain rfl := Subsingleton.allEq b default
  simp [productUniqueIso_hom]

/-- The inverse of the canonical sigma-product comparison, followed by an outer projection. -/
@[reassoc (attr := simp)]
theorem piPiIso_inv_π {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
    [∀ i, HasProduct (X i)] [HasProduct (fun i => ∏ᶜ X i)] (i : I) :
    (piPiIso K X).inv ≫ Pi.π (fun i => ∏ᶜ X i) i =
      Pi.lift (f := X i) fun j => Pi.π (fun p : Σ i, K i => X p.1 p.2) ⟨i, j⟩ := by
  simp only [piPiIso, Pi.lift_comp_π]

/-- The inverse of the canonical sigma-product comparison preserves every leaf projection. -/
@[reassoc]
theorem piPiIso_inv_π_π {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
    [∀ i, HasProduct (X i)] [HasProduct (fun i => ∏ᶜ X i)] (i : I) (j : K i) :
    (piPiIso K X).inv ≫ Pi.π (fun i => ∏ᶜ X i) i ≫ Pi.π (X i) j =
      Pi.π (fun p : Σ i, K i => X p.1 p.2) ⟨i, j⟩ := by
  rw [piPiIso_inv_π_assoc, Pi.lift_comp_π]

/-- The forward canonical sigma-product comparison preserves every leaf projection. -/
@[reassoc (attr := simp)]
theorem piPiIso_hom_π {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
    [∀ i, HasProduct (X i)] [HasProduct (fun i => ∏ᶜ X i)] (p : Σ i, K i) :
    (piPiIso K X).hom ≫ Pi.π (fun p : Σ i, K i => X p.1 p.2) p =
      Pi.π (fun i => ∏ᶜ X i) p.1 ≫ Pi.π (X p.1) p.2 := by
  simp only [piPiIso, Pi.lift_comp_π]

/-- Three-level coherence for the canonical inverse comparisons, with the inner, outer
and flattened product assumptions explicit. The map `reassoc` is characterized by its
leaf projections. -/
theorem piPiIso_inv_assoc
    {I : Type w₁} {K : I → Type w₂} {L : (i : I) → K i → Type w₃}
    {X : (i : I) → (j : K i) → L i j → C}
    [∀ i j, HasProduct (X i j)]
    [∀ i, HasProduct (fun j ↦ ∏ᶜ X i j)]
    [HasProduct (fun i ↦ ∏ᶜ fun j ↦ ∏ᶜ X i j)]
    [∀ i, HasProduct (fun p : Σ j, L i j ↦ X i p.1 p.2)]
    [HasProduct (fun i ↦ ∏ᶜ fun p : Σ j, L i j ↦ X i p.1 p.2)]
    [HasProduct (fun p : Σ i, K i ↦ ∏ᶜ X p.1 p.2)]
    [HasProduct (fun q : Σ p : Σ i, K i, L p.1 p.2 ↦ X q.1.1 q.1.2 q.2)]
    [HasProduct (fun q : Σ i, Σ j, L i j ↦ X q.1 q.2.1 q.2.2)]
    (reassoc :
      (∏ᶜ fun q : Σ i, Σ j, L i j ↦ X q.1 q.2.1 q.2.2) ⟶
        ∏ᶜ fun q : Σ p : Σ i, K i, L p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
    (hreassoc : ∀ i j k,
      reassoc ≫
          Pi.π (fun q : Σ p : Σ i, K i, L p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
            ⟨⟨i, j⟩, k⟩ =
        Pi.π (fun q : Σ i, Σ j, L i j ↦ X q.1 q.2.1 q.2.2)
          ⟨i, ⟨j, k⟩⟩) :
    reassoc ≫
        (piPiIso (fun p : Σ i, K i ↦ L p.1 p.2)
          (fun (p : Σ i, K i) (k : L p.1 p.2) ↦ X p.1 p.2 k)).inv ≫
        (piPiIso K (fun i j ↦ ∏ᶜ X i j)).inv =
      (piPiIso (fun i ↦ Σ j, L i j)
          (fun i (p : Σ j, L i j) ↦ X i p.1 p.2)).inv ≫
        Pi.map (fun i ↦ (piPiIso (L i) (X i)).inv) := by
  apply Pi.hom_ext
  intro i
  apply Pi.hom_ext
  intro j
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, piPiIso_inv_π_π, Pi.map_π, hreassoc]

/-- Naturality of the inverse canonical comparison for source-indexed outer and fiber
equivalences, component morphisms and comparison maps characterized by their projections.
The flat products are inferred from the inner and outer product assumptions. -/
theorem piPiIso_inv_naturality {I : Type w₁} {I' : Type w₁'}
    {K : I → Type w₂} {K' : I' → Type w₂'}
    {X : (i : I) → K i → C} {Y : (i' : I') → K' i' → C}
    [∀ i, HasProduct (X i)]
    [HasProduct (fun i => ∏ᶜ X i)]
    [∀ i', HasProduct (Y i')]
    [HasProduct (fun i' => ∏ᶜ Y i')]
    (eI : I ≃ I') (eK : ∀ i, K i ≃ K' (eI i))
    (f : ∀ i j, X i j ⟶ Y (eI i) (eK i j))
    (flatMap : (∏ᶜ fun p : (Σ i, K i) => X p.1 p.2) ⟶
      (∏ᶜ fun p' : (Σ i', K' i') => Y p'.1 p'.2))
    (iterMap : (∏ᶜ fun i => ∏ᶜ X i) ⟶ (∏ᶜ fun i' => ∏ᶜ Y i'))
    (hFlat : ∀ i j,
      flatMap ≫ Pi.π (fun p' : (Σ i', K' i') => Y p'.1 p'.2) ⟨eI i, eK i j⟩ =
        Pi.π (fun p : (Σ i, K i) => X p.1 p.2) ⟨i, j⟩ ≫ f i j)
    (hIter : ∀ i j,
      iterMap ≫ Pi.π (fun i' => ∏ᶜ Y i') (eI i) ≫ Pi.π (Y (eI i)) (eK i j) =
        Pi.π (fun i => ∏ᶜ X i) i ≫ Pi.π (X i) j ≫ f i j) :
    flatMap ≫ (piPiIso K' Y).inv = (piPiIso K X).inv ≫ iterMap := by
  apply Pi.hom_ext
  intro i'
  apply Pi.hom_ext
  intro j'
  obtain ⟨i, rfl⟩ := eI.surjective i'
  obtain ⟨j, rfl⟩ := (eK i).surjective j'
  calc
    ((flatMap ≫ (piPiIso K' Y).inv) ≫ Pi.π (fun i' => ∏ᶜ Y i') (eI i)) ≫
          Pi.π (Y (eI i)) (eK i j)
        = flatMap ≫ ((piPiIso K' Y).inv ≫ Pi.π (fun i' => ∏ᶜ Y i') (eI i) ≫
          Pi.π (Y (eI i)) (eK i j)) := by
          simp only [Category.assoc]
    _ = flatMap ≫ Pi.π (fun p' : (Σ i', K' i') => Y p'.1 p'.2) ⟨eI i, eK i j⟩ := by
          rw [piPiIso_inv_π_π]
    _ = Pi.π (fun p : (Σ i, K i) => X p.1 p.2) ⟨i, j⟩ ≫ f i j := by
          rw [hFlat]
    _ = ((piPiIso K X).inv ≫ Pi.π (fun i => ∏ᶜ X i) i ≫ Pi.π (X i) j) ≫ f i j := by
          rw [piPiIso_inv_π_π]
    _ = (piPiIso K X).inv ≫ (Pi.π (fun i => ∏ᶜ X i) i ≫ Pi.π (X i) j ≫ f i j) := by
          simp only [Category.assoc]
    _ = (piPiIso K X).inv ≫
          (iterMap ≫ Pi.π (fun i' => ∏ᶜ Y i') (eI i) ≫ Pi.π (Y (eI i)) (eK i j)) := by
          rw [hIter]
    _ = (((piPiIso K X).inv ≫ iterMap) ≫ Pi.π (fun i' => ∏ᶜ Y i') (eI i)) ≫
          Pi.π (Y (eI i)) (eK i j) := by
          simp only [Category.assoc]

/-- The inverse canonical comparison commutes with arbitrary outer and fiber reindexing
maps and component morphisms. No equivalences or separate comparison-map hypotheses are needed. -/
theorem piPiIso_inv_map' {I : Type w₁} {I' : Type w₁'}
    {K : I → Type w₂} {K' : I' → Type w₂'}
    {X : (i : I) → K i → C} {Y : (i' : I') → K' i' → C}
    [∀ i, HasProduct (X i)] [HasProduct (fun i => ∏ᶜ X i)]
    [∀ i', HasProduct (Y i')] [HasProduct (fun i' => ∏ᶜ Y i')]
    (a : I' → I) (b : ∀ i', K' i' → K (a i'))
    (f : ∀ i' j', X (a i') (b i' j') ⟶ Y i' j') :
    Pi.map' (f := fun p : Σ i, K i => X p.1 p.2)
        (g := fun p : Σ i', K' i' => Y p.1 p.2)
        (fun p : Σ i', K' i' => ⟨a p.1, b p.1 p.2⟩)
        (fun p : Σ i', K' i' => f p.1 p.2) ≫ (piPiIso K' Y).inv =
      (piPiIso K X).inv ≫
        Pi.map' (f := fun i => ∏ᶜ X i) (g := fun i' => ∏ᶜ Y i') a
          (fun i' => Pi.map' (f := X (a i')) (g := Y i') (b i') (f i')) := by
  apply Pi.hom_ext
  intro i'
  apply Pi.hom_ext
  intro j'
  simp only [Category.assoc, piPiIso_inv_π_π, piPiIso_inv_π_π_assoc,
    Pi.map'_comp_π]

/-- The forward canonical comparison commutes with the same arbitrary outer and fiber
reindexing maps and component morphisms. -/
theorem piPiIso_hom_map' {I : Type w₁} {I' : Type w₁'}
    {K : I → Type w₂} {K' : I' → Type w₂'}
    {X : (i : I) → K i → C} {Y : (i' : I') → K' i' → C}
    [∀ i, HasProduct (X i)] [HasProduct (fun i => ∏ᶜ X i)]
    [∀ i', HasProduct (Y i')] [HasProduct (fun i' => ∏ᶜ Y i')]
    (a : I' → I) (b : ∀ i', K' i' → K (a i'))
    (f : ∀ i' j', X (a i') (b i' j') ⟶ Y i' j') :
    (piPiIso K X).hom ≫
        Pi.map' (f := fun p : Σ i, K i => X p.1 p.2)
          (g := fun p : Σ i', K' i' => Y p.1 p.2)
          (fun p : Σ i', K' i' => ⟨a p.1, b p.1 p.2⟩)
          (fun p : Σ i', K' i' => f p.1 p.2) =
      Pi.map' (f := fun i => ∏ᶜ X i) (g := fun i' => ∏ᶜ Y i') a
          (fun i' => Pi.map' (f := X (a i')) (g := Y i') (b i') (f i')) ≫
        (piPiIso K' Y).hom := by
  apply Pi.hom_ext
  rintro ⟨i', j'⟩
  simp only [Category.assoc, piPiIso_hom_π, piPiIso_hom_π_assoc,
    Pi.map'_comp_π, Pi.map'_comp_π_assoc]

/-- Flat-to-iterated comparison, directly the inverse of Mathlib's `piPiIso`.
The explicit flat-product assumption is retained for compatibility. -/
def chosenPiPiHom {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
    [∀ i, HasProduct (X i)]
    [HasProduct (fun i => ∏ᶜ X i)]
    [HasProduct (fun p : (Σ i, K i) => X p.1 p.2)] :
    (∏ᶜ fun p : (Σ i, K i) => X p.1 p.2) ⟶ (∏ᶜ fun i => ∏ᶜ X i) :=
  (piPiIso K X).inv

/-- Iterated-to-flat comparison, directly the forward map of Mathlib's `piPiIso`.
The explicit flat-product assumption is retained for compatibility. -/
def chosenPiPiInv {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
    [∀ i, HasProduct (X i)]
    [HasProduct (fun i => ∏ᶜ X i)]
    [HasProduct (fun p : (Σ i, K i) => X p.1 p.2)] :
    (∏ᶜ fun i => ∏ᶜ X i) ⟶ (∏ᶜ fun p : (Σ i, K i) => X p.1 p.2) :=
  (piPiIso K X).hom

@[reassoc (attr := simp)]
theorem chosenPiPiHom_π {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
    [∀ i, HasProduct (X i)]
    [HasProduct (fun i => ∏ᶜ X i)]
    [HasProduct (fun p : (Σ i, K i) => X p.1 p.2)]
    (i : I) :
    chosenPiPiHom (I := I) (K := K) (X := X) ≫ Pi.π (fun i => ∏ᶜ X i) i =
      Pi.lift (f := X i) fun j => Pi.π (fun p : (Σ i, K i) => X p.1 p.2) ⟨i, j⟩ :=
  piPiIso_inv_π i

@[reassoc]
theorem chosenPiPiHom_π_π {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
    [∀ i, HasProduct (X i)]
    [HasProduct (fun i => ∏ᶜ X i)]
    [HasProduct (fun p : (Σ i, K i) => X p.1 p.2)]
    (i : I) (j : K i) :
    chosenPiPiHom (I := I) (K := K) (X := X) ≫ Pi.π (fun i => ∏ᶜ X i) i ≫ Pi.π (X i) j =
      Pi.π (fun p : (Σ i, K i) => X p.1 p.2) ⟨i, j⟩ :=
  piPiIso_inv_π_π i j

@[reassoc (attr := simp)]
theorem chosenPiPiInv_π {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
    [∀ i, HasProduct (X i)]
    [HasProduct (fun i => ∏ᶜ X i)]
    [HasProduct (fun p : (Σ i, K i) => X p.1 p.2)]
    (p : (Σ i, K i)) :
    chosenPiPiInv (I := I) (K := K) (X := X) ≫
        Pi.π (fun p : (Σ i, K i) => X p.1 p.2) p =
      Pi.π (fun i => ∏ᶜ X i) p.1 ≫ Pi.π (X p.1) p.2 :=
  piPiIso_hom_π p

/-- Flat-to-iterated comparison, directly the symmetry of Mathlib's `piPiIso`.
All three original product assumptions are retained for compatibility. -/
noncomputable def chosenPiPiIso {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
    [∀ i, HasProduct (X i)]
    [HasProduct (fun i => ∏ᶜ X i)]
    [HasProduct (fun p : (Σ i, K i) => X p.1 p.2)] :
    (∏ᶜ fun p : (Σ i, K i) => X p.1 p.2) ≅ (∏ᶜ fun i => ∏ᶜ X i) :=
  (piPiIso K X).symm

/-- Three-level associativity for the compatibility maps, with all original product
assumptions retained. The proof forwards to the canonical `piPiIso` coherence lemma. -/
theorem chosenPiPiHom_assoc
    {I : Type w₁} {K : I → Type w₂} {L : (i : I) → K i → Type w₃}
    {X : (i : I) → (j : K i) → L i j → C}
    [∀ i j, HasProduct (X i j)]
    [∀ i, HasProduct (fun j ↦ ∏ᶜ X i j)]
    [HasProduct (fun i ↦ ∏ᶜ fun j ↦ ∏ᶜ X i j)]
    [∀ i, HasProduct (fun p : Σ j, L i j ↦ X i p.1 p.2)]
    [HasProduct (fun i ↦ ∏ᶜ fun p : Σ j, L i j ↦ X i p.1 p.2)]
    [HasProduct (fun p : Σ i, K i ↦ ∏ᶜ X p.1 p.2)]
    [HasProduct (fun q : Σ p : Σ i, K i, L p.1 p.2 ↦ X q.1.1 q.1.2 q.2)]
    [HasProduct (fun q : Σ i, Σ j, L i j ↦ X q.1 q.2.1 q.2.2)]
    (reassoc :
      (∏ᶜ fun q : Σ i, Σ j, L i j ↦ X q.1 q.2.1 q.2.2) ⟶
        ∏ᶜ fun q : Σ p : Σ i, K i, L p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
    (hreassoc : ∀ i j k,
      reassoc ≫
          Pi.π (fun q : Σ p : Σ i, K i, L p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
            ⟨⟨i, j⟩, k⟩ =
        Pi.π (fun q : Σ i, Σ j, L i j ↦ X q.1 q.2.1 q.2.2)
          ⟨i, ⟨j, k⟩⟩) :
    reassoc ≫
        chosenPiPiHom
          (X := fun (p : Σ i, K i) (k : L p.1 p.2) ↦ X p.1 p.2 k) ≫
        chosenPiPiHom (X := fun i j ↦ ∏ᶜ X i j) =
      chosenPiPiHom
          (X := fun i (p : Σ j, L i j) ↦ X i p.1 p.2) ≫
        Pi.map (fun i ↦ chosenPiPiHom (X := X i)) := by
  exact piPiIso_inv_assoc reassoc hreassoc

/-- General naturality/extensionality criterion for `chosenPiPiHom` at the raw
dependent-product level, oriented for direct source-indexed specialization.

We are given source and target nested families

* `X : (i : I) → K i → C` with inner, outer and flat product assumptions,
* `Y : (i' : I') → K' i' → C` with inner, outer and flat product assumptions,

outer and fiber equivalences `eI : I ≃ I'` and `eK : ∀ i, K i ≃ K' (eI i)`,
component morphisms `f i j : X i j ⟶ Y (eI i) (eK i j)`,
and arbitrary comparison maps

* `flatMap : ∏ᶜ (flat X) ⟶ ∏ᶜ (flat Y)`,
* `iterMap : ∏ᶜ (iter X) ⟶ ∏ᶜ (iter Y)`,

with projection hypotheses indexed by source `i j`:

* `flatMap ≫ π_Y ⟨eI i, eK i j⟩ = π_X ⟨i, j⟩ ≫ f i j`,
* `iterMap ≫ π_Y (eI i) ≫ π_Y (eK i j) = π_X i ≫ π_X j ≫ f i j`.

Then `flatMap ≫ chosenPiPiHom_Y = chosenPiPiHom_X ≫ iterMap`.

The source-oriented orientation `I ≃ I'` and `K i ≃ K' (eI i)` is chosen so that
applications whose components are naturally indexed by source positions `i j`
specialize without transports: the hypotheses `hFlat` and `hIter` already use
source indices `i j` on both sides. The proof uses two `Pi.hom_ext`
applications followed by surjectivity of `eI` and `eK` to reduce an arbitrary
target pair `i' j'` to a source pair `i j` in the canonical theorem.
The compatibility proof forwards to `piPiIso_inv_naturality`. -/
theorem chosenPiPiHom_naturality {I I' : Type w₁} {K : I → Type w₂} {K' : I' → Type w₂}
    {X : (i : I) → K i → C} {Y : (i' : I') → K' i' → C}
    [∀ i, HasProduct (X i)]
    [HasProduct (fun i => ∏ᶜ X i)]
    [HasProduct (fun p : (Σ i, K i) => X p.1 p.2)]
    [∀ i', HasProduct (Y i')]
    [HasProduct (fun i' => ∏ᶜ Y i')]
    [HasProduct (fun p' : (Σ i', K' i') => Y p'.1 p'.2)]
    (eI : I ≃ I') (eK : ∀ i, K i ≃ K' (eI i))
    (f : ∀ i j, X i j ⟶ Y (eI i) (eK i j))
    (flatMap : (∏ᶜ fun p : (Σ i, K i) => X p.1 p.2) ⟶
      (∏ᶜ fun p' : (Σ i', K' i') => Y p'.1 p'.2))
    (iterMap : (∏ᶜ fun i => ∏ᶜ X i) ⟶ (∏ᶜ fun i' => ∏ᶜ Y i'))
    (hFlat : ∀ i j,
      flatMap ≫ Pi.π (fun p' : (Σ i', K' i') => Y p'.1 p'.2) ⟨eI i, eK i j⟩ =
        Pi.π (fun p : (Σ i, K i) => X p.1 p.2) ⟨i, j⟩ ≫ f i j)
    (hIter : ∀ i j,
      iterMap ≫ Pi.π (fun i' => ∏ᶜ Y i') (eI i) ≫ Pi.π (Y (eI i)) (eK i j) =
        Pi.π (fun i => ∏ᶜ X i) i ≫ Pi.π (X i) j ≫ f i j) :
    flatMap ≫ chosenPiPiHom (X := Y) = chosenPiPiHom (X := X) ≫ iterMap := by
  exact piPiIso_inv_naturality eI eK f flatMap iterMap hFlat hIter

end

end CategoryTheory.Limits
