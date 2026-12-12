/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Algebraic population genetics: Bernstein populations and genetic algebras

Formal target statements for two foundational theorems of the algebraic theory of Mendelian
inheritance.

1. **Bernstein populations (Bernstein 1923; Lyubich 1992).** A quadratic stochastic operator
   `(V x) k = ∑ i, ∑ j, p i j k * x i * x j` on the probability simplex, with heredity
   coefficients that are symmetric in `i, j`, nonnegative and sum to one over `k`, reaches
   equilibrium in one generation from every state, `V (V x) = V x`, exactly when its algebra
   `(x ∘ y) k = ∑ i, ∑ j, p i j k * x i * y j` satisfies the Bernstein identity
   `(x²)² = ω(x)² x²` on all of `ℝⁿ`, where `ω x = ∑ i, x i` is the weight. In a
   finite-dimensional commutative baric algebra satisfying this identity (a Bernstein algebra), the
   nonzero idempotents are the squares of the elements of weight one; each idempotent `e` of
   weight one gives the Peirce decomposition `ker ω = U_e ⊕ Z_e`, where
   `U_e = {u ∈ ker ω | e u = u / 2}` and `Z_e = {z ∈ ker ω | e z = 0}`, with `U_e U_e ⊆ Z_e`,
   `U_e Z_e ⊆ U_e` and `Z_e Z_e ⊆ U_e`; the idempotents of weight one are the elements
   `e + u + u²` with `u ∈ U_e`, each with a unique `u`; and the dimensions of `U_e` and `Z_e` do
   not depend on `e`, so the type `(1 + dim U_e, dim Z_e)` is an invariant. A Bernstein algebra
   is regular in Lyubich's sense when squares depend only on the values of the invariant linear
   forms (for a population, the gene frequencies); this holds exactly when `U_e Z_e = 0` and
   `Z_e Z_e = 0` for one, equivalently every, idempotent `e` of weight one, and exactly when, modulo
   an ideal that annihilates the algebra, the multiplication is that of the gametic algebra of a
   diploid locus. Every three-dimensional Bernstein algebra has one of six multiplication tables
   (Holgate 1975).
2. **Genetic algebras (Etherington 1939; Schafer 1949).** For a finite-dimensional commutative
   baric algebra, every special train algebra is a genetic algebra in Schafer's sense, and every
   genetic algebra is a train algebra; the commutative duplicate of a genetic algebra is again a
   genetic algebra, whereas the duplicate of a special train algebra need not be a special train
   algebra; the gametic algebra of a diploid autosomal locus with Mendelian segregation and its
   duplicate, the zygotic algebra, are special train algebras, the zygotic algebra satisfying the
   train equation `x³ = ω(x) x²` and the Bernstein (Hardy–Weinberg) identity; the gametic algebra
   of two linked loci with recombination fraction `r` is a special train algebra whose square of
   the kernel of the weight is the linkage-disequilibrium subspace; and the gametic algebra of a
   `2 m`-ploid locus with two alleles under random chromosome segregation is a special train
   algebra (Gonshor 1960), with `N^(k+1)` of dimension `m - k` for `k ≤ m`.

## Conventions

An algebra is a real vector space `A` with a bilinear multiplication `mul : A →ₗ[ℝ] A →ₗ[ℝ] A`,
which need not be associative. Principal powers are indexed from zero: `principalPow mul x n` is
`x^(n+1)` and `principalPowSubmodule mul N n` is `N^(n+1)`. The train condition asks for one
principal-power equation whose coefficients depend on `x` only through its weight; the least
degree of such an equation is the rank of the train algebra. A commutative duplicate is described
by a symmetric bilinear map whose values span it and whose dimension is that of the symmetric
square, which for finite-dimensional `A` makes the induced map from the symmetric square of `A`
an isomorphism.

Sources:
- S. N. Bernstein, *Principe de stationarité et généralisation de la loi de Mendel*, C. R. Acad.
  Sci. Paris 177 (1923), 581–584.
- P. Holgate, *Genetic algebras satisfying Bernstein's stationarity principle*, J. London Math.
  Soc. (2) 9 (1975), 613–623.
- Yu. I. Lyubich, *Mathematical Structures in Population Genetics*, Biomathematics 22,
  Springer-Verlag, Berlin, 1992.
- I. M. H. Etherington, *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258.
- R. D. Schafer, *Structure of genetic algebras*, Amer. J. Math. 71 (1949), 121–135.
- H. Gonshor, *Special train algebras arising in genetics*, Proc. Edinburgh Math. Soc. (2) 12
  (1960), 41–53.
- A. Wörz-Busekros, *Algebras in Genetics*, Lecture Notes in Biomathematics 36, Springer-Verlag,
  Berlin, 1980.
-/

@[expose] public section

namespace WantedExt.Biology.AlgebraicPopulationGeneticsWanted

/-! ## Bernstein populations -/

/-- The multiplication of the algebra of a quadratic stochastic operator with heredity
coefficients `p : Fin n → Fin n → Fin n → ℝ`, on `Fin n → ℝ`:
`heredityMul p x y k = ∑ i, ∑ j, p i j k * x i * y j`. For symmetric `p` it is
`(V (x + y) - V x - V y) / 2` with `V = heredityOperator p`. -/
noncomputable def heredityMul {n : ℕ} (p : Fin n → Fin n → Fin n → ℝ) (x y : Fin n → ℝ) :
    Fin n → ℝ :=
  fun k => ∑ i, ∑ j, p i j k * x i * y j

/-- The quadratic stochastic operator with heredity coefficients `p : Fin n → Fin n → Fin n → ℝ`:
`heredityOperator p x = heredityMul p x x`, that is,
`heredityOperator p x k = ∑ i, ∑ j, p i j k * x i * x j`. For the type frequencies `x` of a
randomly mating population, `p i j k` is the probability that parents of types `i` and `j` have
offspring of type `k`, and `heredityOperator p x` gives the type frequencies of the next
generation. -/
noncomputable def heredityOperator {n : ℕ} (p : Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  heredityMul p x x

/-- **Bernstein's stationarity principle as an algebraic identity** (Bernstein 1923; Lyubich
1992). Let `p : Fin n → Fin n → Fin n → ℝ` be heredity coefficients with `p i j k = p j i k`,
`0 ≤ p i j k` and `∑ k, p i j k = 1`, and let `V = heredityOperator p`. Then:

1. `V` maps the probability simplex `{x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}` into itself;
2. the algebra multiplication `heredityMul p` is commutative;
3. the weight `ω x = ∑ i, x i` is multiplicative:
   `∑ k, heredityMul p x y k = (∑ i, x i) * ∑ j, y j`;
4. (Algebraic characterization of Bernstein stationarity) `V (V x) = V x` for every `x` in the
   simplex if and only if the Bernstein identity `(x²)² = ω(x)² x²`, that is,
   `V (V x) = (∑ i, x i) ^ 2 • V x`, holds for every `x : Fin n → ℝ`. -/
theorem_wanted bernstein_stationarity_iff_bernstein_identity {n : ℕ}
    (p : Fin n → Fin n → Fin n → ℝ) (hsymm : ∀ i j k, p i j k = p j i k)
    (hnonneg : ∀ i j k, 0 ≤ p i j k) (hsum : ∀ i j, ∑ k, p i j k = 1) :
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      (∀ k, 0 ≤ heredityOperator p x k) ∧ ∑ k, heredityOperator p x k = 1) ∧
    (∀ x y : Fin n → ℝ, heredityMul p x y = heredityMul p y x) ∧
    (∀ x y : Fin n → ℝ, ∑ k, heredityMul p x y k = (∑ i, x i) * ∑ j, y j) ∧
    ((∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        heredityOperator p (heredityOperator p x) = heredityOperator p x) ↔
      ∀ x : Fin n → ℝ,
        heredityOperator p (heredityOperator p x) = (∑ i, x i) ^ 2 • heredityOperator p x)

/-! ## Commutative baric algebras and Bernstein algebras -/

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- A commutative baric algebra structure on the real vector space `A`: the bilinear
multiplication `mul` is commutative, `mul x y = mul y x`, and the weight `ω : A →ₗ[ℝ] ℝ` is a
nonzero multiplicative linear map, `ω (mul x y) = ω x * ω y` and `ω ≠ 0`. -/
structure IsCommBaric (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop where
  /-- The multiplication is commutative. -/
  comm : ∀ x y, mul x y = mul y x
  /-- The weight is multiplicative. -/
  map_mul : ∀ x y, ω (mul x y) = ω x * ω y
  /-- The weight is nonzero. -/
  ne_zero : ω ≠ 0

/-- The Peirce subspace `U_e = {u ∈ ker ω | mul e u = (1 / 2) • u}` of an algebra with
multiplication `mul` and weight `ω`, relative to `e : A`. -/
noncomputable def peirceHalf (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (e : A) :
    Submodule ℝ A :=
  LinearMap.ker ω ⊓ LinearMap.ker (mul e - (1 / 2 : ℝ) • (LinearMap.id : A →ₗ[ℝ] A))

/-- The Peirce subspace `Z_e = {z ∈ ker ω | mul e z = 0}` of an algebra with multiplication `mul`
and weight `ω`, relative to `e : A`. -/
noncomputable def peirceZero (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (e : A) :
    Submodule ℝ A :=
  LinearMap.ker ω ⊓ LinearMap.ker (mul e)

/-- **Peirce decomposition and type of a Bernstein algebra** (Lyubich 1992; see also
Wörz-Busekros 1980). Let `(A, mul, ω)` be a finite-dimensional commutative baric real algebra
satisfying the Bernstein identity `mul (mul x x) (mul x x) = ω x ^ 2 • mul x x` for every `x`.
Then:

1. (Idempotents) an element `e` satisfies `e ≠ 0` and `mul e e = e` if and only if
   `e = mul x x` for some `x` with `ω x = 1`;
2. (Peirce decomposition) for every `e` with `ω e = 1` and `mul e e = e`, writing
   `U = peirceHalf mul ω e` and `Z = peirceZero mul ω e`:
   - `U ⊔ Z = LinearMap.ker ω` and `U ⊓ Z = ⊥`;
   - `mul u u' ∈ Z` for all `u, u' ∈ U`, `mul u z ∈ U` for all `u ∈ U` and `z ∈ Z`, and
     `mul z z' ∈ U` for all `z, z' ∈ Z`;
   - (idempotents relative to `e`) an element `f` satisfies `ω f = 1` and `mul f f = f` if and
     only if there is a unique `u ∈ U` with `f = e + u + mul u u`;
3. (Type invariance) for all `e`, `f` with `ω e = 1`, `mul e e = e`, `ω f = 1` and
   `mul f f = f`, the subspaces `peirceHalf mul ω e` and `peirceHalf mul ω f` have the same
   dimension, and so do `peirceZero mul ω e` and `peirceZero mul ω f`. -/
theorem_wanted bernstein_algebra_peirce_decomposition [FiniteDimensional ℝ A]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (hB : ∀ x, mul (mul x x) (mul x x) = ω x ^ 2 • mul x x) :
    (∀ e : A, (e ≠ 0 ∧ mul e e = e) ↔ ∃ x, ω x = 1 ∧ e = mul x x) ∧
    (∀ e : A, ω e = 1 → mul e e = e →
      peirceHalf mul ω e ⊔ peirceZero mul ω e = LinearMap.ker ω ∧
      peirceHalf mul ω e ⊓ peirceZero mul ω e = ⊥ ∧
      (∀ u ∈ peirceHalf mul ω e, ∀ u' ∈ peirceHalf mul ω e,
        mul u u' ∈ peirceZero mul ω e) ∧
      (∀ u ∈ peirceHalf mul ω e, ∀ z ∈ peirceZero mul ω e,
        mul u z ∈ peirceHalf mul ω e) ∧
      (∀ z ∈ peirceZero mul ω e, ∀ z' ∈ peirceZero mul ω e,
        mul z z' ∈ peirceHalf mul ω e) ∧
      ∀ f : A, (ω f = 1 ∧ mul f f = f) ↔
        ∃! u : A, u ∈ peirceHalf mul ω e ∧ f = e + u + mul u u) ∧
    ∀ e f : A, ω e = 1 → mul e e = e → ω f = 1 → mul f f = f →
      Module.finrank ℝ (peirceHalf mul ω e) = Module.finrank ℝ (peirceHalf mul ω f) ∧
      Module.finrank ℝ (peirceZero mul ω e) = Module.finrank ℝ (peirceZero mul ω f)

/-- Lyubich's regularity condition on an algebra `(A, mul, ω)`. A linear form `ℓ : A →ₗ[ℝ] ℝ` is
invariant if `ℓ (mul a a) = ω a * ℓ a` for every `a : A`; for the algebra of a quadratic
stochastic operator `V` this says that `ℓ (V x) = ℓ x` on the probability simplex. The algebra is
regular if squares depend only on the values of the invariant linear forms: `mul x x = mul y y`
whenever `ℓ x = ℓ y` for every invariant linear form `ℓ`. For a quadratic stochastic operator
this says that `V x` is a quadratic function of the values at `x` of invariant linear forms. -/
def IsRegularBernstein (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y : A, (∀ ℓ : A →ₗ[ℝ] ℝ, (∀ a, ℓ (mul a a) = ω a * ℓ a) → ℓ x = ℓ y) →
    mul x x = mul y y

/-- **Lyubich's characterization of regular Bernstein algebras** (Lyubich 1992). Let
`(A, mul, ω)` be a commutative baric real algebra satisfying the Bernstein identity
`mul (mul x x) (mul x x) = ω x ^ 2 • mul x x` for every `x`. Then:

1. (Invariant forms) for every `e` with `ω e = 1` and `mul e e = e`, a linear form `ℓ` is
   invariant, `ℓ (mul a a) = ω a * ℓ a` for every `a`, if and only if `ℓ` vanishes on
   `peirceZero mul ω e` and on every product `mul n m` with `n, m ∈ LinearMap.ker ω`;
2. (Peirce criterion at every idempotent) `IsRegularBernstein mul ω` holds if and only if, for
   every `e` with `ω e = 1` and `mul e e = e`, `mul u z = 0` for all `u ∈ peirceHalf mul ω e`
   and `z ∈ peirceZero mul ω e`, and `mul z z' = 0` for all `z, z' ∈ peirceZero mul ω e`;
3. (Peirce criterion at one idempotent) `IsRegularBernstein mul ω` holds if and only if there is
   an `e` with `ω e = 1` and `mul e e = e` such that `mul a z = 0` for all `a : A` and
   `z ∈ peirceZero mul ω e`;
4. (System of genes) `IsRegularBernstein mul ω` holds if and only if there is a subspace
   `K ≤ LinearMap.ker ω` with `mul a k = 0` for all `a : A` and `k ∈ K` such that
   `mul x y - (1 / 2) • (ω y • x + ω x • y) ∈ K` for all `x y : A`; that is, modulo an ideal
   that annihilates `A`, the multiplication is the gametic multiplication of a diploid locus with
   Mendelian segregation, so that `mul x x` depends only on the class of `x` modulo `K`. -/
theorem_wanted isRegularBernstein_characterization
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (hB : ∀ x, mul (mul x x) (mul x x) = ω x ^ 2 • mul x x) :
    (∀ e : A, ω e = 1 → mul e e = e → ∀ ℓ : A →ₗ[ℝ] ℝ,
      (∀ a, ℓ (mul a a) = ω a * ℓ a) ↔
        (∀ z ∈ peirceZero mul ω e, ℓ z = 0) ∧
          ∀ n ∈ LinearMap.ker ω, ∀ m ∈ LinearMap.ker ω, ℓ (mul n m) = 0) ∧
    (IsRegularBernstein mul ω ↔
      ∀ e : A, ω e = 1 → mul e e = e →
        (∀ u ∈ peirceHalf mul ω e, ∀ z ∈ peirceZero mul ω e, mul u z = 0) ∧
          ∀ z ∈ peirceZero mul ω e, ∀ z' ∈ peirceZero mul ω e, mul z z' = 0) ∧
    (IsRegularBernstein mul ω ↔
      ∃ e : A, ω e = 1 ∧ mul e e = e ∧ ∀ a : A, ∀ z ∈ peirceZero mul ω e, mul a z = 0) ∧
    (IsRegularBernstein mul ω ↔
      ∃ K : Submodule ℝ A, K ≤ LinearMap.ker ω ∧ (∀ a : A, ∀ k ∈ K, mul a k = 0) ∧
        ∀ x y : A, mul x y - (1 / 2 : ℝ) • (ω y • x + ω x • y) ∈ K)

/-- **Classification of three-dimensional Bernstein algebras** (Holgate 1975, over `ℂ`; see
Wörz-Busekros 1980). Let `(A, mul, ω)` be a commutative baric real algebra of dimension three
satisfying the Bernstein identity `mul (mul x x) (mul x x) = ω x ^ 2 • mul x x` for every `x`.
Then `A` has a basis `e, u, z` (the family `![e, u, z]` is linearly independent) with `ω e = 1`,
`ω u = 0`, `ω z = 0` and `mul e e = e`, whose remaining products (the others follow by
commutativity) are given by one of the following six tables:

1. type `(3, 0)`, the gametic algebra of a diploid locus with three alleles:
   `mul e u = (1 / 2) • u`, `mul e z = (1 / 2) • z`, `mul u u = 0`, `mul u z = 0`, `mul z z = 0`;
2. type `(1, 2)`, where `mul x x = ω x ^ 2 • e`: `mul e u = 0`, `mul e z = 0`, `mul u u = 0`,
   `mul u z = 0`, `mul z z = 0`;
3. type `(2, 1)`, the zygotic (Hardy–Weinberg) algebra of a diploid locus with two alleles:
   `mul e u = (1 / 2) • u`, `mul e z = 0`, `mul u u = z`, `mul u z = 0`, `mul z z = 0`;
4. type `(2, 1)`: `mul e u = (1 / 2) • u`, `mul e z = 0`, `mul u u = 0`, `mul u z = 0`,
   `mul z z = 0`;
5. type `(2, 1)`: `mul e u = (1 / 2) • u`, `mul e z = 0`, `mul u u = 0`, `mul u z = 0`,
   `mul z z = u`;
6. type `(2, 1)`: `mul e u = (1 / 2) • u`, `mul e z = 0`, `mul u u = 0`, `mul u z = u`,
   `mul z z = 0`.

Here the type is `(1 + finrank (peirceHalf mul ω e), finrank (peirceZero mul ω e))`. -/
theorem_wanted bernstein_algebra_three_dimensional_classification
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (hB : ∀ x, mul (mul x x) (mul x x) = ω x ^ 2 • mul x x) (h3 : Module.finrank ℝ A = 3) :
    ∃ e u z : A, LinearIndependent ℝ ![e, u, z] ∧ ω e = 1 ∧ ω u = 0 ∧ ω z = 0 ∧
      mul e e = e ∧
      ((mul e u = (1 / 2 : ℝ) • u ∧ mul e z = (1 / 2 : ℝ) • z ∧
          mul u u = 0 ∧ mul u z = 0 ∧ mul z z = 0) ∨
        (mul e u = 0 ∧ mul e z = 0 ∧ mul u u = 0 ∧ mul u z = 0 ∧ mul z z = 0) ∨
        (mul e u = (1 / 2 : ℝ) • u ∧ mul e z = 0 ∧ mul u u = z ∧ mul u z = 0 ∧ mul z z = 0) ∨
        (mul e u = (1 / 2 : ℝ) • u ∧ mul e z = 0 ∧ mul u u = 0 ∧ mul u z = 0 ∧ mul z z = 0) ∨
        (mul e u = (1 / 2 : ℝ) • u ∧ mul e z = 0 ∧ mul u u = 0 ∧ mul u z = 0 ∧ mul z z = u) ∨
        (mul e u = (1 / 2 : ℝ) • u ∧ mul e z = 0 ∧ mul u u = 0 ∧ mul u z = u ∧ mul z z = 0))

/-! ## Train, special train and genetic algebras -/

/-- Principal powers in an algebra with multiplication `mul`: `principalPow mul x n` is the
principal power `x^(n+1)`, where `x^1 = x` and `x^(m+1) = mul (x^m) x`. -/
noncomputable def principalPow (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (x : A) : ℕ → A
  | 0 => x
  | n + 1 => mul (principalPow mul x n) x

/-- Principal powers of a subspace `N` of an algebra with multiplication `mul`:
`principalPowSubmodule mul N n` is `N^(n+1)`, where `N^1 = N` and `N^(m+1)` is the subspace
spanned by the products `mul a b` with `a ∈ N^m` and `b ∈ N`. -/
noncomputable def principalPowSubmodule (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (N : Submodule ℝ A) :
    ℕ → Submodule ℝ A
  | 0 => N
  | n + 1 => Submodule.map₂ mul (principalPowSubmodule mul N n) N

/-- Etherington's principal train condition: there are `r : ℕ` and `γ : ℕ → ℝ` such that every
`x : A` satisfies the principal-power equation
`principalPow mul x r + ∑ i ∈ Finset.range r, (γ i * ω x ^ (r - i)) • principalPow mul x i = 0`,
that is, `x^(r+1) + γ (r - 1) ω(x) x^r + ⋯ + γ 0 ω(x)^r x = 0`, whose coefficients depend on `x`
only through its weight. A commutative baric algebra satisfying it is a train algebra. -/
def IsTrain (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  ∃ (r : ℕ) (γ : ℕ → ℝ), ∀ x : A,
    principalPow mul x r +
      ∑ i ∈ Finset.range r, (γ i * ω x ^ (r - i)) • principalPow mul x i = 0

/-- Etherington's special train condition: the kernel `N = LinearMap.ker ω` of the weight is
nilpotent, `principalPowSubmodule mul N m = ⊥` (that is, `N^(m+1) = 0`) for some `m`, and every
principal power `principalPowSubmodule mul N k` (that is, `N^(k+1)`) is an ideal:
`mul a x ∈ principalPowSubmodule mul N k` for all `a : A` and `x ∈ principalPowSubmodule mul N k`.
A commutative baric algebra satisfying it is a special train algebra. -/
def IsSpecialTrain (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  (∃ m : ℕ, principalPowSubmodule mul (LinearMap.ker ω) m = ⊥) ∧
    ∀ k : ℕ, ∀ a : A, ∀ x ∈ principalPowSubmodule mul (LinearMap.ker ω) k,
      mul a x ∈ principalPowSubmodule mul (LinearMap.ker ω) k

/-- Schafer's genetic condition: for every `k : ℕ`, all `x y : Fin k → A` with
`ω (x i) = ω (y i)` for every `i`, and every noncommutative polynomial
`f : FreeAlgebra ℝ (Fin k)`, the operators obtained by evaluating `f` at the multiplication
operators `mul (x i)`, respectively `mul (y i)`, in `Module.End ℝ A` have the same characteristic
polynomial. Equivalently, the coefficients of the characteristic polynomial of every element
`f(L_{a_1}, …, L_{a_k})` of the transformation algebra of `A`, the algebra generated by the
identity and the multiplication operators `L_a = mul a`, are functions of `ω a_1, …, ω a_k` only.
A commutative baric algebra satisfying it is a genetic algebra. -/
def IsGenetic [FiniteDimensional ℝ A] (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  ∀ (k : ℕ) (x y : Fin k → A), (∀ i, ω (x i) = ω (y i)) → ∀ f : FreeAlgebra ℝ (Fin k),
    LinearMap.charpoly (FreeAlgebra.lift ℝ (fun i => (mul (x i) : Module.End ℝ A)) f) =
      LinearMap.charpoly (FreeAlgebra.lift ℝ (fun i => (mul (y i) : Module.End ℝ A)) f)

/-- The bilinear map `dup : A →ₗ[ℝ] A →ₗ[ℝ] D` exhibits `(D, mulD)` as the commutative duplicate
of `(A, mul)`, in Etherington's sense: `dup` is symmetric, `dup a b = dup b a`; its values span
`D`, `Submodule.map₂ dup ⊤ ⊤ = ⊤`; `2 * Module.finrank ℝ D` equals
`Module.finrank ℝ A * (Module.finrank ℝ A + 1)`, so that for finite-dimensional `A` the linear map
from the symmetric square of `A` induced by `dup` is an isomorphism onto `D`; and the product
satisfies `mulD (dup a b) (dup c d) = dup (mul a b) (mul c d)`. -/
structure IsCommDuplicate {D : Type*} [AddCommGroup D] [Module ℝ D]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (mulD : D →ₗ[ℝ] D →ₗ[ℝ] D) (dup : A →ₗ[ℝ] A →ₗ[ℝ] D) :
    Prop where
  /-- The map `dup` is symmetric. -/
  symm : ∀ a b, dup a b = dup b a
  /-- The values of `dup` span `D`. -/
  span_eq_top : Submodule.map₂ dup ⊤ ⊤ = ⊤
  /-- `D` has the dimension of the symmetric square of `A`. -/
  finrank_eq : 2 * Module.finrank ℝ D = Module.finrank ℝ A * (Module.finrank ℝ A + 1)
  /-- The duplicate multiplication: the product of `dup a b` and `dup c d` is
  `dup (mul a b) (mul c d)`. -/
  mul_apply : ∀ a b c d, mulD (dup a b) (dup c d) = dup (mul a b) (mul c d)

/-- **Special train algebras are genetic, and genetic algebras are train algebras**
(Etherington 1939; Schafer 1949). Let `(A, mul, ω)` be a finite-dimensional commutative baric
real algebra. If it satisfies the special train condition `IsSpecialTrain mul ω`, then it
satisfies Schafer's genetic condition `IsGenetic mul ω`; and if it satisfies `IsGenetic mul ω`,
then it satisfies the principal train condition `IsTrain mul ω`. -/
theorem_wanted isGenetic_of_isSpecialTrain_and_isTrain_of_isGenetic [FiniteDimensional ℝ A]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω) :
    (IsSpecialTrain mul ω → IsGenetic mul ω) ∧ (IsGenetic mul ω → IsTrain mul ω)

/-- **Duplication preserves genetic algebras** (duplication: Etherington 1939; genetic algebras:
Schafer 1949). Let `(A, mul, ω)` be a finite-dimensional commutative
baric real algebra, let `dup : A →ₗ[ℝ] A →ₗ[ℝ] D` exhibit the finite-dimensional `(D, mulD)` as
its commutative duplicate, `IsCommDuplicate mul mulD dup`, and let `ωD : D →ₗ[ℝ] ℝ` satisfy
`ωD (dup a b) = ω a * ω b`. Then `(D, mulD, ωD)` is a commutative baric algebra, and if
`IsGenetic mul ω` holds then `IsGenetic mulD ωD` holds. -/
theorem_wanted isCommBaric_and_isGenetic_of_isCommDuplicate [FiniteDimensional ℝ A]
    {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (mulD : D →ₗ[ℝ] D →ₗ[ℝ] D) (dup : A →ₗ[ℝ] A →ₗ[ℝ] D) (hdup : IsCommDuplicate mul mulD dup)
    (ωD : D →ₗ[ℝ] ℝ) (hωD : ∀ a b, ωD (dup a b) = ω a * ω b) :
    IsCommBaric mulD ωD ∧ (IsGenetic mul ω → IsGenetic mulD ωD)

/-- **Duplication does not preserve special train algebras.** It is not the case that for all
real vector spaces `G` and `Z` with `G` finite-dimensional, every commutative baric algebra
`(G, mul, ω)` satisfying the special train condition `IsSpecialTrain mul ω`, every commutative
duplicate `(Z, mulD)` of it given by `dup` (`IsCommDuplicate mul mulD dup`) and every weight
`ωD : Z →ₗ[ℝ] ℝ` with `ωD (dup a b) = ω a * ω b` satisfy `IsSpecialTrain mulD ωD`.

A counterexample: `G` with basis `e, n₁, n₂`, `ω e = 1`, `ω n₁ = ω n₂ = 0`, and the commutative
multiplication `e e = e`, `e n₁ = n₁ / 2`, `e n₂ = n₂ / 2`, `n₁ n₁ = n₂`, `n₁ n₂ = n₂ n₂ = 0`. Its
kernel `N = ker ω` has `N^2 = ℝ n₂` and `N^3 = 0`, and both are ideals, so `G` is special train.
In its duplicate, writing `a ∘ b = dup a b`, the square of the kernel of `ωD` is spanned by the
`a ∘ b` with `a, b ∈ N`, but `(e ∘ e) (n₁ ∘ n₁) = (e e) ∘ (n₁ n₁) = e ∘ n₂` does not lie in it, so
that square is not an ideal. For the gametic algebra of a diploid locus, where `N^2 = 0`, the
duplicate is special train (`isSpecialTrain_mendelian_gametic_and_zygotic`). -/
theorem_wanted not_isSpecialTrain_of_isCommDuplicate :
    ¬ ∀ (G Z : Type) [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
      [AddCommGroup Z] [Module ℝ Z] (mul : G →ₗ[ℝ] G →ₗ[ℝ] G) (ω : G →ₗ[ℝ] ℝ)
      (mulD : Z →ₗ[ℝ] Z →ₗ[ℝ] Z) (dup : G →ₗ[ℝ] G →ₗ[ℝ] Z) (ωD : Z →ₗ[ℝ] ℝ),
      IsCommBaric mul ω → IsSpecialTrain mul ω → IsCommDuplicate mul mulD dup →
        (∀ a b, ωD (dup a b) = ω a * ω b) → IsSpecialTrain mulD ωD

/-- **The gametic and zygotic algebras of a diploid locus are special train algebras**
(Etherington 1939). Let `(A, mul, ω)` be the gametic algebra of a diploid autosomal locus with
Mendelian segregation: a real vector space `A` with a weight `ω ≠ 0` and the
multiplication `mul x y = (1 / 2) • (ω y • x + ω x • y)`, so that alleles `a`, `b` of weight one
satisfy `mul a b = (1 / 2) • (a + b)`. Let `dup : A →ₗ[ℝ] A →ₗ[ℝ] D` exhibit `(D, mulD)` as its
commutative duplicate, `IsCommDuplicate mul mulD dup`, the zygotic algebra, with a weight
`ωD : D →ₗ[ℝ] ℝ` satisfying `ωD (dup a b) = ω a * ω b`. Then:

1. `(A, mul, ω)` is a commutative baric algebra satisfying the special train condition, and
   `mul x x = ω x • x` for every `x : A`;
2. `(D, mulD, ωD)` is a commutative baric algebra satisfying the special train condition;
3. every `x : D` satisfies the train equation `mulD (mulD x x) x = ωD x • mulD x x` and the
   Bernstein (Hardy–Weinberg) identity `mulD (mulD x x) (mulD x x) = ωD x ^ 2 • mulD x x`. -/
theorem_wanted isSpecialTrain_mendelian_gametic_and_zygotic
    {D : Type*} [AddCommGroup D] [Module ℝ D]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hω : ω ≠ 0)
    (hmul : ∀ x y, mul x y = (1 / 2 : ℝ) • (ω y • x + ω x • y))
    (mulD : D →ₗ[ℝ] D →ₗ[ℝ] D) (dup : A →ₗ[ℝ] A →ₗ[ℝ] D) (hdup : IsCommDuplicate mul mulD dup)
    (ωD : D →ₗ[ℝ] ℝ) (hωD : ∀ a b, ωD (dup a b) = ω a * ω b) :
    IsCommBaric mul ω ∧ IsSpecialTrain mul ω ∧ (∀ x, mul x x = ω x • x) ∧
    IsCommBaric mulD ωD ∧ IsSpecialTrain mulD ωD ∧
    (∀ x, mulD (mulD x x) x = ωD x • mulD x x) ∧
    ∀ x, mulD (mulD x x) (mulD x x) = ωD x ^ 2 • mulD x x

/-! ## Linked loci and polyploidy -/

/-- The gametic multiplication of two linked autosomal loci with recombination fraction `r`, on
`ι₁ × ι₂ → ℝ`, where the gamete `(i, j)` carries allele `i` at the first locus and allele `j` at
the second. On gametes it is
`(i, j) (k, l) = ((1 - r) / 2) ((i, j) + (k, l)) + (r / 2) ((i, l) + (k, j))`, and on frequency
vectors `twoLocusGameticMul r x y g` is
`(1 - r) / 2 * (x g * ∑ h, y h + (∑ h, x h) * y g)` plus
`r / 2 * ((∑ j, x (g.1, j)) * (∑ i, y (i, g.2)) + (∑ j, y (g.1, j)) * (∑ i, x (i, g.2)))`. -/
noncomputable def twoLocusGameticMul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (r : ℝ)
    (x y : ι₁ × ι₂ → ℝ) : ι₁ × ι₂ → ℝ :=
  fun g => (1 - r) / 2 * (x g * (∑ h, y h) + (∑ h, x h) * y g) +
    r / 2 * ((∑ j, x (g.1, j)) * (∑ i, y (i, g.2)) + (∑ j, y (g.1, j)) * (∑ i, x (i, g.2)))

/-- **The gametic algebra of two linked loci is a special train algebra** (in the framework of
Etherington 1939). Let `ι₁` and `ι₂` be nonempty finite sets of alleles at two linked autosomal
loci with recombination fraction `r : ℝ`. Then:

1. there is a bilinear map `mul` with `mul x y = twoLocusGameticMul r x y` for all `x`, `y`;
2. for every such bilinear map `mul` and the weight `ω` with `ω x = ∑ g, x g`, the algebra
   `(ι₁ × ι₂ → ℝ, mul, ω)` is a commutative baric algebra satisfying the special train condition,
   and, writing `N = LinearMap.ker ω`:
   - `principalPowSubmodule mul N 2 = ⊥`, that is, `N^3 = 0`;
   - `mul a z = ((1 - r) / 2) • z` for every `a` with `ω a = 1` and every
     `z ∈ principalPowSubmodule mul N 1 = N^2`;
   - (linkage disequilibrium) if `r ≠ 0`, then `z ∈ N^2` if and only if every row sum
     `∑ j, z (i, j)` and every column sum `∑ i, z (i, j)` of `z` vanishes. -/
theorem_wanted isSpecialTrain_twoLocus_gametic {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (r : ℝ) :
    (∃ mul : (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ),
      ∀ x y, mul x y = twoLocusGameticMul r x y) ∧
    ∀ (mul : (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ))
      (ω : (ι₁ × ι₂ → ℝ) →ₗ[ℝ] ℝ),
      (∀ x y, mul x y = twoLocusGameticMul r x y) → (∀ x, ω x = ∑ g, x g) →
      IsCommBaric mul ω ∧ IsSpecialTrain mul ω ∧
        principalPowSubmodule mul (LinearMap.ker ω) 2 = ⊥ ∧
        (∀ a, ω a = 1 → ∀ z ∈ principalPowSubmodule mul (LinearMap.ker ω) 1,
          mul a z = ((1 - r) / 2) • z) ∧
        (r ≠ 0 → ∀ z : ι₁ × ι₂ → ℝ, z ∈ principalPowSubmodule mul (LinearMap.ker ω) 1 ↔
          (∀ i, ∑ j, z (i, j) = 0) ∧ ∀ j, ∑ i, z (i, j) = 0)

/-- The gametic multiplication of a `2 m`-ploid autosomal locus with two alleles under random
chromosome segregation, on `Fin (m + 1) → ℝ`, where the gamete `k` carries `k` copies of the first
allele among its `m` chromosomes. A zygote formed from gametes `i` and `j` carries `i + j` copies
among its `2 m` chromosomes and produces gamete `k` with the hypergeometric probability
`(i + j).choose k * (2 * m - (i + j)).choose (m - k) / (2 * m).choose m`, so that
`polyploidGameticMul m x y k` is the sum over `i` and `j` of `x i * y j` times that
probability. -/
noncomputable def polyploidGameticMul (m : ℕ) (x y : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun k => ∑ i, ∑ j, x i * y j *
    (((((i : ℕ) + (j : ℕ)).choose (k : ℕ) *
        (2 * m - ((i : ℕ) + (j : ℕ))).choose (m - (k : ℕ)) : ℕ) : ℝ) /
      ((2 * m).choose m : ℝ))

/-- **Gametic algebras of autopolyploids are special train algebras** (Gonshor 1960). Let
`m : ℕ` and consider the gametic algebra of a `2 m`-ploid locus with two alleles under random
chromosome segregation. Then:

1. there is a bilinear map `mul` with `mul x y = polyploidGameticMul m x y` for all `x`, `y`;
2. for every such bilinear map `mul` and the weight `ω` with `ω x = ∑ k, x k`, the algebra
   `(Fin (m + 1) → ℝ, mul, ω)` is a commutative baric algebra satisfying the special train
   condition, and, writing `N = LinearMap.ker ω`:
   - `principalPowSubmodule mul N m = ⊥`, that is, `N^(m+1) = 0`;
   - for every `k ≤ m`, the principal power `principalPowSubmodule mul N k = N^(k+1)` has
     dimension `m - k`. -/
theorem_wanted isSpecialTrain_polyploid_gametic (m : ℕ) :
    (∃ mul : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ),
      ∀ x y, mul x y = polyploidGameticMul m x y) ∧
    ∀ (mul : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
      (ω : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ),
      (∀ x y, mul x y = polyploidGameticMul m x y) → (∀ x, ω x = ∑ k, x k) →
      IsCommBaric mul ω ∧ IsSpecialTrain mul ω ∧
        principalPowSubmodule mul (LinearMap.ker ω) m = ⊥ ∧
        ∀ k : ℕ, k ≤ m →
          Module.finrank ℝ (principalPowSubmodule mul (LinearMap.ker ω) k) = m - k

end WantedExt.Biology.AlgebraicPopulationGeneticsWanted
