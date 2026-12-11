/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MathlibExt.CategoryTheory.Tensor.Fusion

/-! # Fusion ring and fusion rules of a fusion category -/

@[expose] public section

namespace WantedExt.Physics

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MetaMathlibExt
open scoped BigOperators

/-- **Fusion ring and fusion rules of a fusion category.** Over an algebraically closed field,
fix an enumeration `X` of the simple isomorphism classes of a fusion category of positive rank,
with the unit itself at index zero. The Hom dimensions between representatives are the Kronecker
deltas. The coefficient `N a b c` is the dimension of `Hom (X a ⊗ X b) (X c)`; it is also the
dimension of the reverse Hom space and the multiplicity in the finite biproduct decomposition.

The free integer group has one coordinate per representative, with `Pi.single` basis vectors.
Its ring has the ordinary coordinate addition, zero and negation, unit the zero-index basis
vector, and the bilinear product with coefficients `N`. The duality index represents both the
left and the right dual and is involutive; it induces the indicated additive anti-involution
on coordinates. The coefficient identities are associativity, the three duality equalities,
and the two unit laws. The coefficient of the unit in a basis product is the Kronecker delta
between the first factor and the dual of the second. The left regular ring homomorphism acts on
coordinates by matrix-vector multiplication. Its basis matrix has row `c`, column `b` entry
`N a b c`, and the product of two such matrices is the same fusion combination of basis matrices.
The coefficients are natural numbers embedded in integer matrices, with no commutativity
assumption on the ring.

The hypothesis `_hF` specifies the algebraically closed setting; the types and formulas alone
do not need algebraic closure. `_hSimple`, `_hComplete` and `_hUnit` specify the chosen simple
representatives and the unit convention; the coordinates and formulas can be written before
verifying these hypotheses.

Source: P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS (2015),
§3.1 (unital based rings), §4.5, Eq. (4.7) and Lemma 4.5.1 (multiplication and associativity),
Proposition 4.8.1 (left and right duals), and §4.9, Proposition 4.9.1 and the subsequent Hom-space
decomposition, <https://doi.org/10.1090/surv/205>. The source does not present the construction
in this integer-coordinate encoding or state the left regular representation in the bundled
matrix form below. -/
public def_wanted fusionRingAndRules (F : Type*) [Field F] [_hF : IsAlgClosed F]
    (C : Type*) [Category C] [Fusion F C] (hRank : 1 ≤ Fusion.Rank F C)
    (X : Fin (Fusion.Rank F C) → C) (_hSimple : ∀ a, Simple (X a))
    (_hComplete : ∀ Y : C, Simple Y → ∃! a, Nonempty (Y ≅ X a))
    (_hUnit : X ⟨0, hRank⟩ = 𝟙_ C) :
    let I := Fin (Fusion.Rank F C)
    let K := I → ℤ
    let unitIndex : I := ⟨0, hRank⟩
    let basis (a : I) : K := Pi.single a 1
    let N (a b c : I) : ℕ := Module.finrank F ((X a ⊗ X b) ⟶ X c)
    let addCoordinates (x y : K) : K := fun c => x c + y c
    let negCoordinates (x : K) : K := fun c => -x c
    let zeroCoordinates : K := fun _ => 0
    let mulCoordinates (x y : K) : K := fun c => ∑ a, ∑ b, x a * y b * (N a b c : ℤ)
    let matrix (a : I) : Matrix I I ℤ := Matrix.of fun c b => (N a b c : ℤ)
    letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    { data : (Σ R : Ring K, letI := R; (I → I) × (K →+* Matrix I I ℤ)) //
      letI : Ring K := data.1
      let dual := data.2.1
      let represent := data.2.2
      let starCoordinates (x : K) : K := fun c => x (dual c)
      (∀ a b, Module.finrank F (X a ⟶ X b) = if a = b then 1 else 0) ∧
      (∀ a b c, N a b c = Module.finrank F (X c ⟶ (X a ⊗ X b))) ∧
      (∀ a b, Nonempty ((X a ⊗ X b) ≅ biproduct (fun i : Σ c : I, Fin (N a b c) => X i.1))) ∧
      ((0 : K) = zeroCoordinates) ∧
      (∀ x y : K, x + y = addCoordinates x y) ∧
      (∀ x : K, -x = negCoordinates x) ∧
      ((1 : K) = basis unitIndex) ∧
      (∀ x y : K, x * y = mulCoordinates x y) ∧
      (∀ a b, basis a * basis b = fun c => (N a b c : ℤ)) ∧
      (∀ a, Nonempty (X (dual a) ≅ HasLeftDual.leftDual (X a)) ∧
        Nonempty (X (dual a) ≅ HasRightDual.rightDual (X a))) ∧
      Function.Involutive dual ∧
      Function.Involutive starCoordinates ∧
      (∀ a, starCoordinates (basis a) = basis (dual a)) ∧
      (∀ x y : K, starCoordinates (x * y) = starCoordinates y * starCoordinates x) ∧
      (∀ a b c d, (∑ e, N a b e * N e c d) = ∑ e, N b c e * N a e d) ∧
      (∀ a b c, N a b c = N b (dual c) (dual a) ∧
        N a b c = N (dual a) c b ∧ N a b c = N (dual b) (dual a) (dual c)) ∧
      (∀ a b, N unitIndex a b = (if a = b then 1 else 0) ∧
        N a unitIndex b = (if a = b then 1 else 0)) ∧
      (∀ a b, N a b unitIndex = if a = dual b then 1 else 0) ∧
      (∀ a, represent (basis a) = matrix a) ∧
      (∀ x y : K, (represent x).mulVec y = x * y) ∧
      (∀ a b, matrix a * matrix b = ∑ c, (N a b c : ℤ) • matrix c) }

end WantedExt.Physics
