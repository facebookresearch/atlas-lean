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

namespace FusionRingAndRules

/-- The specification returned by `fusionRingAndRules`. For representatives `X` and
`N a b c = dim Hom (X a ⊗ X b) (X c)`, its values are a ring structure on `Fin r → ℤ`, where
`r = Fusion.Rank F C`, an index map `dual` and a ring homomorphism `represent` into integer
matrices, subject to these conditions:

- The Hom dimensions between representatives are Kronecker deltas.
- `N a b c` is also the dimension of `Hom (X c) (X a ⊗ X b)` and the multiplicity of `X c` in a
  biproduct decomposition of `X a ⊗ X b`.
- The ring has coordinatewise zero, addition and negation, the index-zero basis vector as unit,
  and the bilinear product with coefficients `N`.
- `X (dual a)` is isomorphic to the left and the right dual of `X a`, `dual` is involutive, and
  reindexing coordinates by `dual` reverses products.
- `N` satisfies the associativity identity, the three duality equalities, the unit laws at index
  zero, and `N a b 0 = δ_{a, dual b}`.
- `represent` sends each basis vector `a` to its fusion matrix, with row `c`, column `b` entry
  `N a b c`, and acts by left multiplication.

Index zero is only the ring's unit index here; that the representative there is the monoidal unit
is the hypothesis `hUnit` of `fusionRingAndRules`. -/
abbrev Data (F : Type*) [Field F] (C : Type*) [Category C] [Fusion F C]
    (hRank : 1 ≤ Fusion.Rank F C) (X : Fin (Fusion.Rank F C) → C) : Type _ :=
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
      (∀ a, Nonempty (X (dual a) ≅ HasLeftDual.leftDual (X a)) ∧
        Nonempty (X (dual a) ≅ HasRightDual.rightDual (X a))) ∧
      Function.Involutive dual ∧
      (∀ x y : K, starCoordinates (x * y) = starCoordinates y * starCoordinates x) ∧
      (∀ a b c d, (∑ e, N a b e * N e c d) = ∑ e, N b c e * N a e d) ∧
      (∀ a b c, N a b c = N b (dual c) (dual a) ∧
        N a b c = N (dual a) c b ∧ N a b c = N (dual b) (dual a) (dual c)) ∧
      (∀ a b, N unitIndex a b = (if a = b then 1 else 0) ∧
        N a unitIndex b = (if a = b then 1 else 0)) ∧
      (∀ a b, N a b unitIndex = if a = dual b then 1 else 0) ∧
      (∀ a, represent (basis a) = matrix a) ∧
      (∀ x y : K, (represent x).mulVec y = x * y) }

variable {F : Type*} [Field F] {C : Type*} [Category C] [Fusion F C]
  {hRank : 1 ≤ Fusion.Rank F C} {X : Fin (Fusion.Rank F C) → C}

local notation "ι" => Fin (Fusion.Rank F C)
local notation "K" => ι → ℤ
local notation "basis" => fun a : ι => (Pi.single a (1 : ℤ) : K)
local notation "N" => fun a b c : ι => Module.finrank F ((X a ⊗ X b) ⟶ X c)

variable (w : Data F C hRank X)

/-- The product of two simple basis elements has the fusion multiplicities as its coordinates.
Source: Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* (2015), Eq. (4.7). -/
theorem basis_mul (w : Data F C hRank X) (a b : ι) :
    letI : Ring K := w.val.1
    basis a * basis b = fun c => (N a b c : ℤ) := by
  dsimp only
  have hw := w.property
  dsimp only at hw
  rcases hw with ⟨_, _, _, _, _, _, _, hmul, _⟩
  rw [hmul]
  funext c
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- Reindexing coordinates by the duality index is involutive.
Source: Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* (2015), Definition 3.1.3. -/
theorem star_involutive : Function.Involutive (fun (x : K) c => x (w.val.2.1 c)) := by
  have hw := w.property
  dsimp only at hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, hdual, _⟩
  intro x
  funext c
  exact congrArg x (hdual c)

/-- The coordinate anti-involution sends a simple basis element to the basis element of its dual.
Source: Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* (2015), Definition 3.1.3
and Proposition 4.9.1. -/
theorem star_basis (a : ι) :
    (fun c => basis a (w.val.2.1 c)) = basis (w.val.2.1 a) := by
  have hw := w.property
  dsimp only at hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, hdual, _⟩
  funext c
  have heq : w.val.2.1 c = a ↔ c = w.val.2.1 a :=
    ⟨fun h => by rw [← h, hdual c], fun h => by rw [h, hdual a]⟩
  simp [Pi.single_apply, heq]

/-- The product of two left fusion matrices is the fusion combination of the basis matrices.
Derived here for the integer matrices of the left regular representation. -/
theorem matrix_mul (w : Data F C hRank X) (a b : ι) :
    let M (v : ι) : Matrix ι ι ℤ := Matrix.of fun c j => (N v j c : ℤ)
    M a * M b = ∑ c, (N a b c : ℤ) • M c := by
  intro M
  have hw := w.property
  dsimp only at hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, hassoc, _⟩
  ext d c
  simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have he : (∑ e, (N a b e : ℤ) * N e c d) = ∑ e, (N b c e : ℤ) * N a e d := by
    exact_mod_cast hassoc a b c d
  rw [he]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end FusionRingAndRules

/-- **Fusion ring and fusion rules of a fusion category.** Over an algebraically closed field,
fix an enumeration `X` of the simple isomorphism classes of a fusion category of positive rank,
with the unit itself at index zero. The Hom dimensions between representatives are the Kronecker
deltas. The coefficient `N a b c` is the dimension of `Hom (X a ⊗ X b) (X c)`; it is also the
dimension of the reverse Hom space and the multiplicity in the finite biproduct decomposition.

The free integer group has one coordinate per representative, with `Pi.single` basis vectors.
Its ring has ordinary coordinate addition, zero and negation, the zero-index basis vector as unit,
and the bilinear product with coefficients `N`. The duality index represents both the left and the
right dual and is involutive, and reindexing the coordinates by it reverses products. The
coefficient identities are associativity, the three duality equalities and the two unit laws. The
coefficient of the unit in a basis product is the Kronecker delta between the first factor and the
dual of the second. The left regular ring homomorphism acts on coordinates by left multiplication,
and its basis matrix for `a` has row `c`, column `b` entry `N a b c`. The coefficients are natural
numbers embedded in integer matrices, with no commutativity assumption on the ring.

The basis product, the involution and its action on basis vectors, and the matrix product law are
stated explicitly by the proved accessors in `FusionRingAndRules`.

The hypothesis `_hSimple` is the page's and carries a leading underscore: it follows from
`hComplete`, since `Fusion.Rank F C` counts the isomorphism classes of simple objects.

Source: P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS (2015),
§3.1 (unital based rings), §4.5, Eq. (4.7) and Lemma 4.5.1 (multiplication and associativity),
Proposition 4.8.1 (left and right duals), and §4.9, Proposition 4.9.1 and the subsequent Hom-space
decomposition, <https://doi.org/10.1090/surv/205>. The source does not prove the construction
in this integer-coordinate encoding or state the left regular representation in this bundled
matrix form. -/
public def_wanted fusionRingAndRules (F : Type*) [Field F] [IsAlgClosed F]
    (C : Type*) [Category C] [Fusion F C] (hRank : 1 ≤ Fusion.Rank F C)
    (X : Fin (Fusion.Rank F C) → C) (_hSimple : ∀ a, Simple (X a))
    (hComplete : ∀ Y : C, Simple Y → ∃! a, Nonempty (Y ≅ X a))
    (hUnit : X ⟨0, hRank⟩ = 𝟙_ C) : FusionRingAndRules.Data F C hRank X

end WantedExt.Physics
