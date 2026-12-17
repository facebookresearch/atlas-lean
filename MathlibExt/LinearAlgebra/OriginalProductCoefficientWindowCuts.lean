/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.OriginalLinearWindowAssemblyTransport

/-!
# Coefficient maps of actual product terms and indexed-window cuts

The original term is an actual dependent product of module carriers. Coefficients
map each original coordinate by its supplied linear map. Indexed-window cuts
retain the original index maps. Naturality is equality of these concrete
coordinate maps, with no categorical product exchange or expected comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace LinearMap

universe uR u v w t

variable {R : Type uR} [Ring R] {I : Type w}
    (X : I → Type u) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    (Y : I → Type v) [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
    (A : ℕ → Type t) (index : ∀ r, A r → I)

/-- **Actual original product coefficient map.**

The supplied coordinate maps \(f_i:X_i\to Y_i\) give the actual map
\((x_i)_i\mapsto(f_i(x_i))_i\) on the original dependent products.

Source: derived here.
-/
def originalProductCoefficientMap (f : ∀ i, X i →ₗ[R] Y i) :
    (∀ i, X i) →ₗ[R] (∀ i, Y i) := LinearMap.piMap f

/-- **Actual original indexed-window coordinate cut.**

For the supplied original index map \(a_r:A_r\to I\), cut the actual
product tuple to \((x_{a_r(j)})_{j\in A_r}\).

Source: derived here.
-/
def originalIndexedWindowCut (r : ℕ) :
    (∀ i, X i) →ₗ[R] (∀ a : A r, X (index r a)) where
  toFun x a := x (index r a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Actual product coefficient map commutes with every original window cut.**

Coordinatewise, \(f_{a_r(j)}(x_{a_r(j)})\) is the same value on the two
paths through the product coefficient map and original indexed-window cut.

Source: derived here.
-/
theorem originalProductCoefficientMap_windowCut
    (f : ∀ i, X i →ₗ[R] Y i) (r : ℕ) :
    (originalIndexedWindowCut Y A index r).comp (originalProductCoefficientMap X Y f) =
      (LinearMap.piMap (fun a : A r => f (index r a))).comp
        (originalIndexedWindowCut X A index r) := by
  ext x a
  rfl

/-- **All original coordinate cuts jointly detect zero in an actual product.**

If every original index occurs in some window and all actual cuts of \(x\)
are zero, then every original coordinate of \(x\) is zero.

Source: derived here.
-/
theorem originalIndexedWindowCuts_jointly_zero
    (hcover : ∀ i : I, ∃ r a, index r a = i) (x : ∀ i, X i)
    (hx : ∀ r, originalIndexedWindowCut X A index r x = 0) : x = 0 := by
  funext i
  obtain ⟨r, a, h⟩ := hcover i
  have he := congrFun (hx r) a
  change x (index r a) = 0 at he
  simpa only [h] using he

/-- **Injective coefficient maps reflect zero of the original product term.**

If each supplied original \(f_i\) is injective, then the actual product
coefficient map is injective, with no product exactness premise.

Source: derived here.
-/
theorem originalProductCoefficientMap_injective
    (f : ∀ i, X i →ₗ[R] Y i) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (originalProductCoefficientMap X Y f) := by
  intro x y h
  funext i
  exact hf i (congrFun h i)

/-- **Surjective coefficient maps lift the original product term coordinatewise.**

If every supplied \(f_i\) is surjective, each target product tuple has an
actual original product preimage, with its original coordinates retained.

Source: derived here.
-/
theorem originalProductCoefficientMap_surjective
    (f : ∀ i, X i →ₗ[R] Y i) (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (originalProductCoefficientMap X Y f) := by
  intro y
  choose x hx using fun i => hf i (y i)
  exact ⟨x, funext hx⟩

/-- **Actual original product coefficient maps compose coordinatewise.**

For \(f_i:X_i\to Y_i\), \(g_i:Y_i\to Z_i\), the product map for
\(g_i\circ f_i\) is the composition of the actual two product maps.

Source: derived here.
-/
theorem originalProductCoefficientMap_comp
    (Z : I → Type*) [∀ i, AddCommGroup (Z i)] [∀ i, Module R (Z i)]
    (f : ∀ i, X i →ₗ[R] Y i) (g : ∀ i, Y i →ₗ[R] Z i) :
    originalProductCoefficientMap X Z (fun i => (g i).comp (f i)) =
      (originalProductCoefficientMap Y Z g).comp (originalProductCoefficientMap X Y f) := by
  ext x i
  rfl

end LinearMap
