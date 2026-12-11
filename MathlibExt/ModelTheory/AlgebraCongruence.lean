/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Defs.Unbundled
public import MathlibExt.ModelTheory.FiniteTypeAlgebra

/-!
# Congruences of a finite-type algebra

We use Mathlib's first-order structures for the operations of an algebra. A congruence is an
ordinary equivalence relation on the carrier that is preserved by all the operations, including
nullary operations. The kernel relation of a homomorphism is a congruence.

## References

* S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition,
  Chapter II, Definition 5.1 (p. 35) and Theorem 6.8 (p. 44).
  <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf>.
-/

@[expose] public section

namespace FirstOrder.Language

open Structure

universe u v w w'

/-- **Congruence of an algebra.** An equivalence relation on an algebra of finite type is a
congruence if, whenever two input tuples are related coordinatewise, the values of each operation
on those tuples are related. The quantifier includes symbols of arity zero. -/
structure IsAlgebraCongruence (L : Language.{u, v}) (A : Type w) [L.Structure A]
    [L.IsFiniteTypeAlgebra A] (r : A → A → Prop) : Prop where
  /-- The underlying relation is an equivalence relation. -/
  isEquiv : IsEquiv A r
  /-- Every fundamental operation preserves the relation. -/
  compatible : ∀ {n : ℕ} (f : L.Functions n) (x y : Fin n → A),
    (∀ i, r (x i) (y i)) → r (funMap f x) (funMap f y)

/-- Two elements of a finite-type algebra are congruent modulo the kernel of a homomorphism
when their images are equal. This relation is an algebra congruence. -/
theorem Hom.isAlgebraCongruence_ker {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] [L.IsFiniteTypeAlgebra A] (φ : L.Hom A B) :
    IsAlgebraCongruence L A (fun x y => φ x = φ y) := by
  refine ⟨IsEquiv.of_equivalence ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_⟩
  intro n f x y hxy
  rw [φ.map_fun f x, φ.map_fun f y]
  exact congrArg (fun z : Fin n → B => funMap f z) (funext hxy)

end FirstOrder.Language
