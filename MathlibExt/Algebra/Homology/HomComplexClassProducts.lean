/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexClassActions

/-!
# Native graded products descended through actual representative boundaries

The original cocycle product descends through both actual coboundary arguments.
The left argument uses the native signed witness, and the right argument uses
the original unscaled witness. Two native additive quotient descents construct
the resulting bilinear product of the unchanged native cohomology groups.

The product retains its original degree equation, associativity, units and
actual cochain-map actions. No product on desired output objects is supplied
as an assumption and no derived-functor or resolution factory is constructed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M N P : CochainComplex C ℤ}

def rightProductCocycleClass {n m t : ℤ} (hnt : n + m = t) (z : Cocycle K L n) :
    Cocycle L M m →+ CohomologyClass K M t where
  toFun w := mk (z.comp w hnt)
  map_zero' := by
    have hz : z.comp (0 : Cocycle L M m) hnt = 0 := by
      apply Cocycle.ext
      simp [Cocycle.comp]
    rw [hz, mk_zero]
  map_add' w w' := by
    have hz : z.comp (w + w') hnt = z.comp w hnt + z.comp w' hnt := by
      apply Cocycle.ext
      simp [Cocycle.comp, Cochain.comp_add]
    rw [hz, mk_add]

def productLeftCocycle {n m t : ℤ} (hnt : n + m = t) (z : Cocycle K L n) :
    CohomologyClass L M m →+ CohomologyClass K M t :=
  descAddMonoidHom (rightProductCocycleClass hnt z) (by
    intro w hw
    change mk (z.comp w hnt) = 0
    exact (mk_eq_zero_iff _).mpr (cocycle_comp_mem_coboundaries_right z w hnt hw))

private theorem productLeftCocycle_mk {n m t : ℤ} (hnt : n + m = t)
    (z : Cocycle K L n) (w : Cocycle L M m) :
    productLeftCocycle hnt z (mk w) = mk (z.comp w hnt) := rfl

def leftProductCocycleHom {n m t : ℤ} (hnt : n + m = t) :
    Cocycle K L n →+ (CohomologyClass L M m →+ CohomologyClass K M t) where
  toFun z := productLeftCocycle hnt z
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    refine CohomologyClass.rec ?_ y
    intro w
    rw [productLeftCocycle_mk, AddMonoidHom.zero_apply]
    have hz : (0 : Cocycle K L n).comp w hnt = 0 := by
      apply Cocycle.ext
      simp [Cocycle.comp]
    rw [hz, mk_zero]
  map_add' z z' := by
    apply AddMonoidHom.ext
    intro y
    refine CohomologyClass.rec ?_ y
    intro w
    simp only [productLeftCocycle_mk, AddMonoidHom.add_apply]
    have hz : (z + z').comp w hnt = z.comp w hnt + z'.comp w hnt := by
      apply Cocycle.ext
      simp [Cocycle.comp, Cochain.add_comp]
    rw [hz, mk_add]

/-- **The original native cocycle product descends through both actual boundary arguments.**

**Hypotheses.** Let `C` be preadditive with independent worlds. Let `K,L,M`
be actual integer-indexed cochain complexes and let `n,m,t` be integers with
the original equation `n+m=t`. The result is bilinear on the native classes
from `K` to `L` and from `L` to `M`, with values in degree `t` classes
from `K` to `M`. Both quotient relations are proved from their actual
lower-degree witnesses, including the native sign in the left relation.

Source: derived here. -/
def gradedProduct {n m t : ℤ} (hnt : n + m = t) :
    CohomologyClass K L n →+ (CohomologyClass L M m →+ CohomologyClass K M t) := by
  exact descAddMonoidHom (leftProductCocycleHom hnt) (by
    intro z hz
    change productLeftCocycle hnt z = 0
    apply AddMonoidHom.ext
    intro y
    refine CohomologyClass.rec ?_ y
    intro w
    rw [productLeftCocycle_mk, AddMonoidHom.zero_apply]
    exact (mk_eq_zero_iff _).mpr (cocycle_comp_mem_coboundaries_left z w hnt hz))

/-- **The descended product has the original native cocycle product as representative.**

**Hypotheses.** In a preadditive category take actual composable native
cocycles `z,w` of degrees `n,m`, with the original equation `n+m=t`.
The product of their unchanged native classes is the native class of their
actual original cocycle product, with that same degree equation.

Source: derived here. -/
@[simp]
theorem gradedProduct_mk_mk {n m t : ℤ} (hnt : n + m = t)
    (z : Cocycle K L n) (w : Cocycle L M m) :
    gradedProduct hnt (mk z) (mk w) = mk (z.comp w hnt) := rfl

/-- **The native graded product preserves sums in its original left argument.**

**Hypotheses.** Use a preadditive category, actual composable complexes,
the degree equation `n+m=t`, classes `x,x'` of degree `n` and `y` of degree `m`.
The product of the left sum is the sum of the two original products.

Source: derived here. -/
theorem gradedProduct_add_left {n m t : ℤ} (hnt : n + m = t)
    (x x' : CohomologyClass K L n) (y : CohomologyClass L M m) :
    gradedProduct hnt (x + x') y = gradedProduct hnt x y + gradedProduct hnt x' y := by
  exact congrArg (fun f : CohomologyClass L M m →+ CohomologyClass K M t => f y)
    ((gradedProduct hnt).map_add x x')

/-- **The native graded product preserves sums in its original right argument.**

**Hypotheses.** Use a preadditive category, actual composable complexes,
the degree equation `n+m=t`, a degree `n` class `x` and degree `m` classes `y,y'`.
The right sum is retained by the actual descended additive map.

Source: derived here. -/
theorem gradedProduct_add_right {n m t : ℤ} (hnt : n + m = t)
    (x : CohomologyClass K L n) (y y' : CohomologyClass L M m) :
    gradedProduct hnt x (y + y') = gradedProduct hnt x y + gradedProduct hnt x y' :=
  (gradedProduct hnt x).map_add y y'

/-- **An actual zero left class has zero native graded product.**

**Hypotheses.** In a preadditive category take the original degree equation
`n+m=t` and any degree `m` class `y : L → M`. The product with the
native zero degree `n` class from `K` to `L` is zero.

Source: derived here. -/
@[simp]
theorem gradedProduct_zero_left {n m t : ℤ} (hnt : n + m = t)
    (y : CohomologyClass L M m) : gradedProduct hnt (0 : CohomologyClass K L n) y = 0 := by
  have h : gradedProduct hnt (0 : CohomologyClass K L n) = 0 := map_zero _
  simpa only [AddMonoidHom.zero_apply] using
    congrArg (fun f : CohomologyClass L M m →+ CohomologyClass K M t => f y) h

/-- **An actual zero right class has zero native graded product.**

**Hypotheses.** In a preadditive category take the original degree equation
`n+m=t` and any degree `n` class `x : K → L`. The product with the
native zero degree `m` class from `L` to `M` is zero.

Source: derived here. -/
@[simp]
theorem gradedProduct_zero_right {n m t : ℤ} (hnt : n + m = t)
    (x : CohomologyClass K L n) : gradedProduct hnt x (0 : CohomologyClass L M m) = 0 :=
  (gradedProduct hnt x).map_zero

/-- **The native graded product retains negatives in its original left argument.**

**Hypotheses.** Use a preadditive category, actual complexes and the original
degree equation `n+m=t`. The product of a negative degree `n` class with
a degree `m` class is the negative of their actual product.

Source: derived here. -/
theorem gradedProduct_neg_left {n m t : ℤ} (hnt : n + m = t)
    (x : CohomologyClass K L n) (y : CohomologyClass L M m) :
    gradedProduct hnt (-x) y = -gradedProduct hnt x y := by
  exact congrArg (fun f : CohomologyClass L M m →+ CohomologyClass K M t => f y)
    ((gradedProduct hnt).map_neg x)

/-- **The native graded product retains negatives in its original right argument.**

**Hypotheses.** Use a preadditive category, actual complexes and the original
degree equation `n+m=t`. The actual descended additive map retains the
negative of every original degree `m` class in its right argument.

Source: derived here. -/
theorem gradedProduct_neg_right {n m t : ℤ} (hnt : n + m = t)
    (x : CohomologyClass K L n) (y : CohomologyClass L M m) :
    gradedProduct hnt x (-y) = -gradedProduct hnt x y :=
  (gradedProduct hnt x).map_neg y

/-- **Associativity retains the original three graded representative degrees.**

**Hypotheses.** Let `C` be preadditive and take actual composable complexes
`K,L,M,N`. Take classes `x,y,z` of degrees `n₁,n₂,n₃`, intermediate equations
`n₁+n₂=n₁₂`, `n₂+n₃=n₂₃`, and the original total equation
`n₁+n₂+n₃=n₁₂₃`. The two descended products agree with precisely the
degree charts of native cochain associativity.

Source: derived here. -/
theorem gradedProduct_assoc {n₁ n₂ n₃ n₁₂ n₂₃ n₁₂₃ : ℤ}
    (x : CohomologyClass K L n₁) (y : CohomologyClass L M n₂)
    (z : CohomologyClass M N n₃) (h₁₂ : n₁ + n₂ = n₁₂)
    (h₂₃ : n₂ + n₃ = n₂₃) (h₁₂₃ : n₁ + n₂ + n₃ = n₁₂₃) :
    gradedProduct (show n₁₂ + n₃ = n₁₂₃ by rw [← h₁₂, h₁₂₃])
        (gradedProduct h₁₂ x y) z =
      gradedProduct (show n₁ + n₂₃ = n₁₂₃ by rw [← h₂₃, ← h₁₂₃, add_assoc])
        x (gradedProduct h₂₃ y z) := by
  refine CohomologyClass.rec ?_ x
  intro a
  refine CohomologyClass.rec ?_ y
  intro b
  refine CohomologyClass.rec ?_ z
  intro c
  simp only [gradedProduct_mk_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.comp_assoc (a : Cochain K L n₁) (b : Cochain L M n₂)
    (c : Cochain M N n₃) h₁₂ h₂₃ h₁₂₃

/-- **The native degree-zero identity class is a left unit in every degree.**

**Hypotheses.** Let `C` be preadditive and take any native degree `n`
class `x : K → L`. Its product with the original zero cocycle of the
source identity is `x`, using the actual degree equation `0+n=n`.

Source: derived here. -/
@[simp]
theorem gradedProduct_id_left {n : ℤ} (x : CohomologyClass K L n) :
    gradedProduct (zero_add n) (mk (Cocycle.ofHom (𝟙 K))) x = x := by
  refine CohomologyClass.rec ?_ x
  intro z
  rw [gradedProduct_mk_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.id_comp (z : Cochain K L n)

/-- **The native degree-zero identity class is a right unit in every degree.**

**Hypotheses.** Let `C` be preadditive and take any native degree `n`
class `x : K → L`. The product with the original zero cocycle of the
target identity is `x`, with the actual degree equation `n+0=n`.

Source: derived here. -/
@[simp]
theorem gradedProduct_id_right {n : ℤ} (x : CohomologyClass K L n) :
    gradedProduct (add_zero n) x (mk (Cocycle.ofHom (𝟙 L))) = x := by
  refine CohomologyClass.rec ?_ x
  intro z
  rw [gradedProduct_mk_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.comp_id (z : Cochain K L n)

/-- **The descended degree-zero product retains ordinary actual map composition.**

**Hypotheses.** In a preadditive category take actual cochain maps
`f : K ⟶ L`, `g : L ⟶ M`. The product of their original native
degree-zero classes is the original class of `f≫g`.

Source: derived here. -/
theorem gradedProduct_mk_ofHom (f : K ⟶ L) (g : L ⟶ M) :
    gradedProduct (zero_add 0) (mk (Cocycle.ofHom f)) (mk (Cocycle.ofHom g)) =
      mk (Cocycle.ofHom (f ≫ g)) := by
  rw [gradedProduct_mk_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact (Cochain.ofHom_comp f g).symm

/-- **The product with an original source-map class is its actual precomposition action.**

**Hypotheses.** In a preadditive category take an actual map `f : K ⟶ L`
and a degree `n` native class `x : L → M`. Multiplication by the original
degree-zero class of `f` is the actual descended precomposition map.

Source: derived here. -/
theorem gradedProduct_mk_ofHom_left (f : K ⟶ L) {n : ℤ}
    (x : CohomologyClass L M n) :
    gradedProduct (zero_add n) (mk (Cocycle.ofHom f)) x = precomp f n x := by
  refine CohomologyClass.rec ?_ x
  intro z
  rw [gradedProduct_mk_mk, precomp_mk]
  rfl

/-- **The product with an original target-map class is its actual postcomposition action.**

**Hypotheses.** In a preadditive category take an actual map `g : L ⟶ M`
and a degree `n` native class `x : K → L`. Multiplication by the original
degree-zero class of `g` is the actual descended postcomposition map.

Source: derived here. -/
theorem gradedProduct_mk_ofHom_right (g : L ⟶ M) {n : ℤ}
    (x : CohomologyClass K L n) :
    gradedProduct (add_zero n) x (mk (Cocycle.ofHom g)) = postcomp g n x := by
  refine CohomologyClass.rec ?_ x
  intro z
  rw [gradedProduct_mk_mk, postcomp_mk]
  rfl

/-- **Actual source actions retain the native graded product.**

**Hypotheses.** In a preadditive category take an actual cochain map
`f : K ⟶ L`, classes `x : L → M`, `y : M → N` of degrees `n,m`,
and `n+m=t`. Precomposition of the product is the product with the actual
precomposition of its original left factor.

Source: derived here. -/
theorem gradedProduct_precomp (f : K ⟶ L) {n m t : ℤ} (hnt : n + m = t)
    (x : CohomologyClass L M n) (y : CohomologyClass M N m) :
    gradedProduct hnt (precomp f n x) y = precomp f t (gradedProduct hnt x y) := by
  refine CohomologyClass.rec ?_ x
  intro z
  refine CohomologyClass.rec ?_ y
  intro w
  simp only [gradedProduct_mk_mk, precomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom f)
    (z : Cochain L M n) (w : Cochain M N m) hnt

/-- **Actual target actions retain the native graded product.**

**Hypotheses.** In a preadditive category take an actual cochain map
`g : M ⟶ N`, classes `x : K → L`, `y : L → M` of degrees `n,m`,
and `n+m=t`. Postcomposition of the product is the product with the actual
postcomposition of its original right factor.

Source: derived here. -/
theorem gradedProduct_postcomp (g : M ⟶ N) {n m t : ℤ} (hnt : n + m = t)
    (x : CohomologyClass K L n) (y : CohomologyClass L M m) :
    postcomp g t (gradedProduct hnt x y) = gradedProduct hnt x (postcomp g m y) := by
  refine CohomologyClass.rec ?_ x
  intro z
  refine CohomologyClass.rec ?_ y
  intro w
  simp only [gradedProduct_mk_mk, postcomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.comp_assoc_of_third_is_zero_cochain (z : Cochain K L n)
    (w : Cochain L M m) (Cochain.ofHom g) hnt

/-- **The actual middle cochain map can act on either original product factor.**

**Hypotheses.** In a preadditive category take an actual cochain map
`g : L ⟶ M`, classes `x : K → L`, `y : M → N` of degrees `n,m`,
and `n+m=t`. Acting on the left factor by postcomposition or on the right
factor by precomposition gives the same native graded product.

Source: derived here. -/
theorem gradedProduct_middle_action (g : L ⟶ M) {n m t : ℤ} (hnt : n + m = t)
    (x : CohomologyClass K L n) (y : CohomologyClass M N m) :
    gradedProduct hnt (postcomp g n x) y = gradedProduct hnt x (precomp g m y) := by
  refine CohomologyClass.rec ?_ x
  intro z
  refine CohomologyClass.rec ?_ y
  intro w
  simp only [gradedProduct_mk_mk, postcomp_mk, precomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.comp_assoc_of_second_is_zero_cochain (z : Cochain K L n)
    (Cochain.ofHom g) (w : Cochain M N m) hnt

/-- **Actual homotopic middle maps give the same native graded products.**

**Hypotheses.** In a preadditive category take actual maps `g,g' : L ⟶ M`,
an actual homotopy `h : Homotopy g g'`, classes `x : K → L`, `y : M → N`
of degrees `n,m`, and `n+m=t`. The original product with the first middle
postcomposition equals the product with the second middle precomposition.
The signed actual homotopy witness, rather than an assumed comparison, proves equality.

Source: derived here. -/
theorem gradedProduct_middle_homotopy {g g' : L ⟶ M} (h : Homotopy g g')
    {n m t : ℤ} (hnt : n + m = t) (x : CohomologyClass K L n)
    (y : CohomologyClass M N m) :
    gradedProduct hnt (postcomp g n x) y = gradedProduct hnt x (precomp g' m y) := by
  rw [gradedProduct_middle_action]
  exact congrArg (fun v => gradedProduct hnt x v)
    (congrArg (fun f : CohomologyClass M N m →+ CohomologyClass L N m => f y)
      (precomp_eq_of_homotopy h m))

end CochainComplex.HomComplex.CohomologyClass
