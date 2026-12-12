/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Connecting

/-!
# The connecting map between B-homology complexes

The ordinary homology of a mixed complex carries the square-zero B operator.
The nonsplit connecting map is an actual map from the successor B complex to
the negative B complex. Its differential equation is precisely the explicit
minus sign in Bδ + δB = 0.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex.NonsplitConnecting

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual ordinary homology objects with differential B. -/
def homologyBComplex (M : MixedComplex C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => M.underlying.homology n) (M.homologyB)
    (fun n => M.homologyB_comp n)

/-- The same homology objects with differential negative B. -/
def negativeHomologyBComplex (M : MixedComplex C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => M.underlying.homology n) (fun n => -(M.homologyB n))
    (fun n => by simp only [neg_comp, comp_neg, M.homologyB_comp, neg_zero])

/-- The actual successor homology objects and their B differential. -/
def successorHomologyBComplex (M : MixedComplex C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => M.underlying.homology (n + 1)) (fun n => M.homologyB (n + 1))
    (fun n => M.homologyB_comp (n + 1))

/-- An original mixed map acts on the actual B-homology complex. -/
def homologyBComplexMap {M N : MixedComplex C} (f : M ⟶ N) :
    homologyBComplex M ⟶ homologyBComplex N :=
  CochainComplex.ofHom (fun n => HomologicalComplex.homologyMap f.underlying n)
    (fun n => M.homologyB_naturality n f)

/-- An original mixed map also preserves the negative B differential. -/
def negativeHomologyBComplexMap {M N : MixedComplex C} (f : M ⟶ N) :
    negativeHomologyBComplex M ⟶ negativeHomologyBComplex N :=
  CochainComplex.ofHom (fun n => HomologicalComplex.homologyMap f.underlying n) (fun n => by
    rw [comp_neg, neg_comp, M.homologyB_naturality n f])

/-- The map on successor B-homology complexes. -/
def successorHomologyBComplexMap {M N : MixedComplex C} (f : M ⟶ N) :
    successorHomologyBComplex M ⟶ successorHomologyBComplex N :=
  CochainComplex.ofHom (fun n => HomologicalComplex.homologyMap f.underlying (n + 1))
    (fun n => M.homologyB_naturality (n + 1) f)

@[simp]
theorem homologyBComplexMap_f {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    (homologyBComplexMap f).f n = HomologicalComplex.homologyMap f.underlying n := rfl

@[simp]
theorem negativeHomologyBComplexMap_f {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    (negativeHomologyBComplexMap f).f n = HomologicalComplex.homologyMap f.underlying n := rfl

@[simp]
theorem successorHomologyBComplexMap_f {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    (successorHomologyBComplexMap f).f n = HomologicalComplex.homologyMap f.underlying (n + 1) := rfl

/-- The native nonsplit connecting morphisms form a map with differential negative B. -/
def connectingBComplexMap (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) :
    successorHomologyBComplex S.X₃ ⟶ negativeHomologyBComplex S.X₁ :=
  CochainComplex.ofHom (connecting S hS) (fun n => by
    rw [comp_neg, connecting_homologyB_eq_neg, neg_neg])

/-- Every component is the actual native connecting morphism. -/
@[simp]
theorem connectingBComplexMap_f (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) (n : ℕ) :
    (connectingBComplexMap S hS).f n = connecting S hS n := rfl

/-- The connecting B-complex map is natural in a diagram of actual mixed short complexes. -/
theorem connectingBComplexMap_naturality {S T : ShortComplex (MixedComplex C)}
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact)
    (hT : (T.map (MixedComplex.underlyingFunctor C)).ShortExact) (φ : S ⟶ T) :
    connectingBComplexMap S hS ≫ negativeHomologyBComplexMap φ.τ₁ =
      successorHomologyBComplexMap φ.τ₃ ≫ connectingBComplexMap T hT := by
  apply HomologicalComplex.hom_ext
  intro n
  exact connecting_naturality S hS hT φ n

/-- Identity mixed maps preserve the B-homology complexes strictly. -/
@[simp]
theorem homologyBComplexMap_id (M : MixedComplex C) :
    homologyBComplexMap (𝟙 M) = 𝟙 (homologyBComplex M) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact HomologicalComplex.homologyMap_id M.underlying n

/-- Composition of actual mixed maps keeps the order on B-homology. -/
theorem homologyBComplexMap_comp {M N P : MixedComplex C} (f : M ⟶ N) (g : N ⟶ P) :
    homologyBComplexMap (f ≫ g) = homologyBComplexMap f ≫ homologyBComplexMap g := by
  apply HomologicalComplex.hom_ext
  intro n
  exact HomologicalComplex.homologyMap_comp f.underlying g.underlying n

end MixedComplex.NonsplitConnecting
