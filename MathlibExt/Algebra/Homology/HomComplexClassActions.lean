/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexBoundaryProducts

/-!
# Actual cochain-map actions on native Hom-complex classes

Native cocycle precomposition and postcomposition descend through their
actual lower-degree boundary witnesses. They give additive maps on the same
native cohomology groups, retain identities and composition, and commute with
one another. Actual homotopies give equal descended maps in every degree.

The constructions use arbitrary original cochain maps. They assume no
quasi-isomorphism, injectivity, bound or resolution factory.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M N : CochainComplex C ℤ}

def precompCocycleClass (f : K ⟶ L) (n : ℤ) : Cocycle L M n →+ CohomologyClass K M n where
  toFun z := mk (z.precomp f)
  map_zero' := by
    have hz : (0 : Cocycle L M n).precomp f = 0 := by
      apply Cocycle.ext
      simp [Cocycle.precomp]
    rw [hz, mk_zero]
  map_add' z w := by
    have hz : (z + w).precomp f = z.precomp f + w.precomp f := by
      apply Cocycle.ext
      simp [Cocycle.precomp, Cochain.comp_add]
    rw [hz, mk_add]

def postcompCocycleClass (g : L ⟶ M) (n : ℤ) : Cocycle K L n →+ CohomologyClass K M n where
  toFun z := mk (z.postcomp g)
  map_zero' := by
    have hz : (0 : Cocycle K L n).postcomp g = 0 := by
      apply Cocycle.ext
      simp [Cocycle.postcomp]
    rw [hz, mk_zero]
  map_add' z w := by
    have hz : (z + w).postcomp g = z.postcomp g + w.postcomp g := by
      apply Cocycle.ext
      simp [Cocycle.postcomp, Cochain.add_comp]
    rw [hz, mk_add]

/-- **The actual precomposition map retains a native lower-degree boundary witness.**

**Hypotheses.** Let `C` be preadditive with independent worlds, let
`f : K ⟶ L` be an actual cochain map, and let `z : L → M` be a native
degree `n` cocycle that is a coboundary. Its precomposition is a coboundary
whose witness is the original witness precomposed by the zero cochain of `f`.

Source: derived here. -/
theorem precomp_mem_coboundaries (f : K ⟶ L) {n : ℤ}
    (z : Cocycle L M n) (hz : z ∈ coboundaries L M n) :
    z.precomp f ∈ coboundaries K M n := by
  obtain ⟨p, hp, a, ha⟩ := hz
  apply (mem_coboundaries_iff (z.precomp f) p hp).mpr
  refine ⟨(Cochain.ofHom f).comp a (zero_add p), ?_⟩
  rw [δ_ofHom_comp, ha]
  rfl

/-- **The actual postcomposition map retains a native lower-degree boundary witness.**

**Hypotheses.** Let `C` be preadditive with independent worlds, let
`g : L ⟶ M` be an actual cochain map, and let `z : K → L` be a native
degree `n` coboundary cocycle. The postcomposed witness is its original
lower-degree witness followed by the native zero cochain of `g`.

Source: derived here. -/
theorem postcomp_mem_coboundaries (g : L ⟶ M) {n : ℤ}
    (z : Cocycle K L n) (hz : z ∈ coboundaries K L n) :
    z.postcomp g ∈ coboundaries K M n := by
  obtain ⟨p, hp, a, ha⟩ := hz
  apply (mem_coboundaries_iff (z.postcomp g) p hp).mpr
  refine ⟨a.comp (Cochain.ofHom g) (add_zero p), ?_⟩
  rw [δ_comp_ofHom, ha]
  rfl

/-- **An arbitrary actual cochain map acts by precomposition on native classes.**

**Hypotheses.** Let `C` be preadditive with independent object and morphism
universes, take an actual cochain map `f : K ⟶ L` and any degree `n`.
The additive map sends the class of a native cocycle `z : L → M` to the
class of its actual native precomposition. The native quotient constructor
uses the proved original lower-degree boundary witness.

Source: derived here. -/
def precomp (f : K ⟶ L) (n : ℤ) : CohomologyClass L M n →+ CohomologyClass K M n := by
  exact descAddMonoidHom (precompCocycleClass f n) (by
    intro z hz
    change mk (z.precomp f) = 0
    exact (mk_eq_zero_iff _).mpr (precomp_mem_coboundaries f z hz))

/-- **An arbitrary actual cochain map acts by postcomposition on native classes.**

**Hypotheses.** Let `C` be preadditive with independent worlds, take an
actual cochain map `g : L ⟶ M` and any degree `n`. The additive map sends
the class of a native cocycle `z : K → L` to the class of its actual native
postcomposition, using the original lower-degree boundary witness for descent.

Source: derived here. -/
def postcomp (g : L ⟶ M) (n : ℤ) : CohomologyClass K L n →+ CohomologyClass K M n := by
  exact descAddMonoidHom (postcompCocycleClass g n) (by
    intro z hz
    change mk (z.postcomp g) = 0
    exact (mk_eq_zero_iff _).mpr (postcomp_mem_coboundaries g z hz))

/-- **The descended precomposition map retains the actual original cocycle.**

**Hypotheses.** In a preadditive category take an actual cochain map
`f : K ⟶ L` and a native degree `n` cocycle `z : L → M`.
Precomposition of its native class is the class of the actual precomposed cocycle.

Source: derived here. -/
@[simp]
theorem precomp_mk (f : K ⟶ L) {n : ℤ} (z : Cocycle L M n) :
    precomp f n (mk z) = mk (z.precomp f) := rfl

/-- **The descended postcomposition map retains the actual original cocycle.**

**Hypotheses.** In a preadditive category take an actual cochain map
`g : L ⟶ M` and a native degree `n` cocycle `z : K → L`.
Postcomposition of its native class is the class of its original postcomposed cocycle.

Source: derived here. -/
@[simp]
theorem postcomp_mk (g : L ⟶ M) {n : ℤ} (z : Cocycle K L n) :
    postcomp g n (mk z) = mk (z.postcomp g) := rfl

/-- **The identity source map preserves every actual native class.**

**Hypotheses.** Let `C` be preadditive and let `x` be a native degree `n`
cohomology class from `K` to `L`. Precomposition by the identity of its
original source is the original class, with the same representative.

Source: derived here. -/
@[simp]
theorem precomp_id {n : ℤ} (x : CohomologyClass K L n) : precomp (𝟙 K) n x = x := by
  refine CohomologyClass.rec ?_ x
  intro z
  rw [precomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (Cochain.ofHom (𝟙 K)).comp (z : Cochain K L n) (zero_add n) = z
  exact Cochain.id_comp _

/-- **The identity target map preserves every actual native class.**

**Hypotheses.** Let `C` be preadditive and let `x` be a degree `n` native
class from `K` to `L`. Postcomposition by the original target identity
preserves the original class and its representative.

Source: derived here. -/
@[simp]
theorem postcomp_id {n : ℤ} (x : CohomologyClass K L n) : postcomp (𝟙 L) n x = x := by
  refine CohomologyClass.rec ?_ x
  intro z
  rw [postcomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (z : Cochain K L n).comp (Cochain.ofHom (𝟙 L)) (add_zero n) = z
  exact Cochain.comp_id _

/-- **Actual source-map composition retains its contravariant order on classes.**

**Hypotheses.** In a preadditive category take actual composable cochain maps
`f : K ⟶ L`, `g : L ⟶ M`, and a native degree `n` class `x : M → N`.
Precomposition by `f≫g` is precomposition first by `g`, then by `f`.
The original maps and representative components are retained.

Source: derived here. -/
theorem precomp_comp (f : K ⟶ L) (g : L ⟶ M) {n : ℤ}
    (x : CohomologyClass M N n) : precomp (f ≫ g) n x = precomp f n (precomp g n x) := by
  refine CohomologyClass.rec ?_ x
  intro z
  simp only [precomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  simp [Cocycle.precomp, Cochain.zero_cochain_comp_v, Category.assoc]

/-- **Actual target-map composition retains its covariant order on classes.**

**Hypotheses.** In a preadditive category take actual maps `f : L ⟶ M`,
`g : M ⟶ N` and a degree `n` native class `x : K → L`.
Postcomposition by `f≫g` is the two successive actual postcompositions.

Source: derived here. -/
theorem postcomp_comp (f : L ⟶ M) (g : M ⟶ N) {n : ℤ}
    (x : CohomologyClass K L n) : postcomp (f ≫ g) n x = postcomp g n (postcomp f n x) := by
  refine CohomologyClass.rec ?_ x
  intro z
  simp only [postcomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  simp [Cocycle.postcomp, Cochain.comp_zero_cochain_v, Category.assoc]

/-- **Actual source and target actions commute on the same native class.**

**Hypotheses.** In a preadditive category take actual cochain maps
`f : K ⟶ L`, `g : M ⟶ N` and a degree `n` native class `x : L → M`.
Postcomposition after precomposition equals precomposition after postcomposition.
Both sides retain the original two maps and the original representative.

Source: derived here. -/
theorem precomp_postcomp (f : K ⟶ L) (g : M ⟶ N) {n : ℤ}
    (x : CohomologyClass L M n) : postcomp g n (precomp f n x) =
      precomp f n (postcomp g n x) := by
  refine CohomologyClass.rec ?_ x
  intro z
  simp only [precomp_mk, postcomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  simp [Cocycle.precomp, Cocycle.postcomp, Cochain.zero_cochain_comp_v,
    Cochain.comp_zero_cochain_v, Category.assoc]

/-- **An actual source homotopy gives equal descended maps in every degree.**

**Hypotheses.** Let `C` be preadditive, let `f,g : K ⟶ L` be actual
cochain maps and supply `h : Homotopy f g`. Their actual additive
precomposition maps on native degree `n` classes agree for every integer `n`.
The explicit signed homotopy boundary proves equality on every representative.

Source: derived here. -/
theorem precomp_eq_of_homotopy {f g : K ⟶ L} (h : Homotopy f g) (n : ℤ) :
    precomp (M := M) f n = precomp g n := by
  apply AddMonoidHom.ext
  intro x
  refine CohomologyClass.rec ?_ x
  intro z
  simp only [precomp_mk]
  exact mk_precomp_eq_of_homotopy h z

/-- **An actual target homotopy gives equal descended maps in every degree.**

**Hypotheses.** Let `C` be preadditive, let `f,g : L ⟶ M` be actual
cochain maps and supply an actual homotopy between them. Their actual
additive postcomposition maps on native degree `n` classes agree for every
integer `n`, by the original unscaled lower-degree homotopy witness.

Source: derived here. -/
theorem postcomp_eq_of_homotopy {f g : L ⟶ M} (h : Homotopy f g) (n : ℤ) :
    postcomp (K := K) f n = postcomp g n := by
  apply AddMonoidHom.ext
  intro x
  refine CohomologyClass.rec ?_ x
  intro z
  simp only [postcomp_mk]
  exact mk_postcomp_eq_of_homotopy h z

/-- **The degree-zero source action retains ordinary cochain-map composition.**

**Hypotheses.** In a preadditive category take actual cochain maps
`f : K ⟶ L`, `g : L ⟶ M`. Precomposition of the native degree-zero
class of `g` is the original class of the actual composite `f≫g`.

Source: derived here. -/
theorem precomp_mk_ofHom (f : K ⟶ L) (g : L ⟶ M) :
    precomp f 0 (mk (Cocycle.ofHom g)) = mk (Cocycle.ofHom (f ≫ g)) := by
  rw [precomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (Cochain.ofHom f).comp (Cochain.ofHom g) (zero_add 0) = Cochain.ofHom (f ≫ g)
  exact (Cochain.ofHom_comp f g).symm

/-- **The degree-zero target action retains ordinary cochain-map composition.**

**Hypotheses.** In a preadditive category take actual cochain maps
`f : K ⟶ L`, `g : L ⟶ M`. Postcomposition of the original class
of `f` is the native degree-zero class of the actual composite `f≫g`.

Source: derived here. -/
theorem postcomp_mk_ofHom (f : K ⟶ L) (g : L ⟶ M) :
    postcomp g 0 (mk (Cocycle.ofHom f)) = mk (Cocycle.ofHom (f ≫ g)) := by
  rw [postcomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (Cochain.ofHom f).comp (Cochain.ofHom g) (add_zero 0) = Cochain.ofHom (f ≫ g)
  exact (Cochain.ofHom_comp f g).symm

end CochainComplex.HomComplex.CohomologyClass
