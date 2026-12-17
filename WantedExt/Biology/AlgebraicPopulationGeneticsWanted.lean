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

Ten statements to prove from the algebraic theory of Mendelian inheritance, in two groups. The
exact hypotheses and conclusions are in the docstrings of the statements. An algebra here is a
real vector space with a bilinear product that need not be associative. A commutative baric
algebra is one whose product is commutative and which carries a weight: a linear form $\omega$,
not identically zero, with $\omega(xy) = \omega(x)\,\omega(y)$ for all $x$ and $y$.

1. **Bernstein populations.** A quadratic stochastic operator on the probability simplex of
   $\mathbb{R}^n$, with symmetric nonnegative heredity coefficients that sum to one, reaches
   equilibrium after one generation from every state exactly when its algebra satisfies the
   Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$ on all of $\mathbb{R}^n$. For commutative
   baric algebras satisfying this identity, three further statements give the idempotents and,
   in finite dimension, the Peirce decomposition relative to an idempotent of weight one, whose
   two summands have dimensions that do not depend on the idempotent; Lyubich's characterization
   of regular Bernstein algebras; and six multiplication tables, one of which every
   three-dimensional such algebra has.
2. **Train and genetic algebras.** For finite-dimensional commutative baric algebras, special
   train algebras are genetic in Schafer's sense, and genetic algebras are train algebras. The
   commutative duplicate of a genetic algebra is genetic, whereas the duplicate of a special
   train algebra need not be special train. The gametic algebra of a diploid locus with Mendelian
   segregation and its duplicate, the zygotic algebra, are special train algebras, and so are the
   gametic algebras of two linked loci and of a $2m$-ploid locus with two alleles, with stated
   principal powers of the kernel of the weight.

## References

- S. N. Bernstein, *Principe de stationarité et généralisation de la loi de Mendel*, C. R. Acad.
  Sci. Paris 177 (1923), 581–584 (not read; unverified). Credited for the stationarity
  statement.
- P. Holgate, *Genetic algebras satisfying Bernstein's stationarity principle*, J. London Math.
  Soc. (2) 9 (1975), 613–623 (not read; unverified). Credited for the three-dimensional
  classification.
- Yu. I. Lyubich, *Mathematical Structures in Population Genetics*, Biomathematics 22,
  Springer-Verlag, Berlin, 1992 (not read; unverified). Credited for the stationarity statement,
  the Peirce decomposition and regular Bernstein algebras.
- I. M. H. Etherington, *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258
  (not read; unverified). Credited for baric, train and special train algebras, duplication and
  the gametic and zygotic algebras.
- R. D. Schafer, *Structure of genetic algebras*, Amer. J. Math. 71 (1949), 121–135
  (not read; unverified). Credited for genetic algebras.
- H. Gonshor, *Special train algebras arising in genetics*, Proc. Edinburgh Math. Soc. (2) 12
  (1960), 41–53 (not read; unverified). Credited for the autopolyploid statement.
- A. Wörz-Busekros, *Algebras in Genetics*, Lecture Notes in Biomathematics 36, Springer-Verlag,
  Berlin, 1980 (not read; unverified). Credited as a secondary account of Bernstein algebras.
-/

@[expose] public section

namespace WantedExt.Biology.AlgebraicPopulationGeneticsWanted

/-! ## Bernstein populations -/

/-- **Bernstein's stationarity principle as an algebraic identity, as a statement to prove.**

Let $n \ge 0$, and let $p_{ijk}$, for $i, j, k \in \{1, \dots, n\}$, be real numbers with
$p_{ijk} = p_{jik}$, $p_{ijk} \ge 0$ and $\sum_{k=1}^n p_{ijk} = 1$ for all $i, j, k$. For
$x, y \in \mathbb{R}^n$ define the product $x \circ y \in \mathbb{R}^n$ and the quadratic
stochastic operator $V$ by
$$(x \circ y)_k = \sum_{i=1}^n \sum_{j=1}^n p_{ijk}\, x_i\, y_j, \qquad V(x) = x \circ x,$$
and let $\omega(x) = \sum_{i=1}^n x_i$ be the weight of $x$. Let $\Delta$ be the probability
simplex, the set of $x \in \mathbb{R}^n$ with $x_i \ge 0$ for every $i$ and $\omega(x) = 1$.
Then the following four statements hold.

1. $V$ maps $\Delta$ into itself: for $x \in \Delta$, every coordinate of $V(x)$ is nonnegative
   and $\omega(V(x)) = 1$.
2. The product is commutative: $x \circ y = y \circ x$ for all $x, y \in \mathbb{R}^n$.
3. The weight is multiplicative: $\omega(x \circ y) = \omega(x)\,\omega(y)$ for all
   $x, y \in \mathbb{R}^n$.
4. (Stationarity.) $V(V(x)) = V(x)$ for every $x \in \Delta$ if and only if
   $V(V(x)) = \omega(x)^2\, V(x)$ for every $x \in \mathbb{R}^n$, that is, if and only if the
   Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$, with $x^2 = x \circ x$, holds for every
   $x \in \mathbb{R}^n$.

Source: credited to S. N. Bernstein, *Principe de stationarité et généralisation de la loi de
Mendel*, C. R. Acad. Sci. Paris 177 (1923), 581–584 (not read; unverified), and to Yu. I.
Lyubich, *Mathematical Structures in Population Genetics*, Biomathematics 22, Springer-Verlag,
Berlin, 1992 (not read; unverified). Which of statements 1 to 4 each work contains, and under
which hypotheses, has not been checked; the exact form above is this file's formulation. -/
theorem_wanted bernstein_stationarity_iff_bernstein_identity {n : ℕ}
    (p : Fin n → Fin n → Fin n → ℝ) (hsymm : ∀ i j k, p i j k = p j i k)
    (hnonneg : ∀ i j k, 0 ≤ p i j k) (hsum : ∀ i j, ∑ k, p i j k = 1) :
    let heredityMul : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ := fun x y k =>
      ∑ i, ∑ j, p i j k * x i * y j
    let V : (Fin n → ℝ) → Fin n → ℝ := fun x => heredityMul x x
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      (∀ k, 0 ≤ V x k) ∧ ∑ k, V x k = 1) ∧
    (∀ x y : Fin n → ℝ, heredityMul x y = heredityMul y x) ∧
    (∀ x y : Fin n → ℝ, ∑ k, heredityMul x y k = (∑ i, x i) * ∑ j, y j) ∧
    ((∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → V (V x) = V x) ↔
      ∀ x : Fin n → ℝ, V (V x) = (∑ i, x i) ^ 2 • V x)

/-! ## Commutative baric algebras and Bernstein algebras -/

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- **Commutative baric algebra.** Let $A$ be a real vector space with a bilinear product
$(x, y) \mapsto xy$, not assumed associative, and let $\omega \colon A \to \mathbb{R}$ be a
linear form. Then $A$ is a commutative baric algebra with weight $\omega$ when the product is
commutative, $xy = yx$ for all $x, y \in A$, and the weight is multiplicative and not
identically zero: $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and
$\omega(x) \ne 0$ for some $x \in A$.

Source: the notion of a baric algebra is credited to I. M. H. Etherington, *Genetic algebras*,
Proc. Roy. Soc. Edinburgh 59 (1939), 242–258 (not read; unverified). Requiring the product to be
commutative and the scalars to be the real numbers is this file's convention. -/
structure IsCommBaric (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop where
  /-- **Commutativity.** The product is commutative: $xy = yx$ for all $x, y \in A$.

  Source: derived here. -/
  comm : ∀ x y, mul x y = mul y x
  /-- **Multiplicative weight.** The weight is multiplicative:
  $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$.

  Source: a defining condition of a baric algebra, credited to I. M. H. Etherington, *Genetic
  algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258 (not read; unverified). -/
  map_mul : ∀ x y, ω (mul x y) = ω x * ω y
  /-- **Nonzero weight.** The weight is not identically zero: $\omega(x) \ne 0$ for some
  $x \in A$.

  Source: a defining condition of a baric algebra, credited to I. M. H. Etherington, *Genetic
  algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258 (not read; unverified). -/
  ne_zero : ω ≠ 0

/-- **Peirce decomposition and type of a Bernstein algebra, as a statement to prove.**

Let $A$ be a finite-dimensional real vector space with a bilinear product $(x, y) \mapsto xy$
and a linear form $\omega \colon A \to \mathbb{R}$ making $A$ a commutative baric algebra:
$xy = yx$ and $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and $\omega$ is not
identically zero. Assume the Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$ for every
$x \in A$, where $x^2 = xx$. Let $N = \ker \omega$, and for $e \in A$ define the Peirce
subspaces
$$U_e = \{u \in N : eu = \tfrac12 u\}, \qquad Z_e = \{z \in N : ez = 0\}.$$
Then the following three statements hold.

1. (Idempotents.) An element $e \in A$ satisfies $e \ne 0$ and $e^2 = e$ if and only if
   $e = x^2$ for some $x \in A$ with $\omega(x) = 1$.
2. (Peirce decomposition.) For every $e \in A$ with $\omega(e) = 1$ and $e^2 = e$:
   - $U_e + Z_e = N$ and $U_e \cap Z_e = 0$;
   - $uu' \in Z_e$ for all $u, u' \in U_e$; $uz \in U_e$ for all $u \in U_e$ and $z \in Z_e$;
     and $zz' \in U_e$ for all $z, z' \in Z_e$;
   - an element $f \in A$ satisfies $\omega(f) = 1$ and $f^2 = f$ if and only if there is
     exactly one $u \in U_e$ with $f = e + u + u^2$.
3. (Invariance of dimensions.) For all $e, f \in A$ with $\omega(e) = \omega(f) = 1$, $e^2 = e$
   and $f^2 = f$, one has $\dim U_e = \dim U_f$ and $\dim Z_e = \dim Z_f$.

Source: credited to Yu. I. Lyubich, *Mathematical Structures in Population Genetics*,
Biomathematics 22, Springer-Verlag, Berlin, 1992 (not read; unverified), and to
A. Wörz-Busekros, *Algebras in Genetics*, Lecture Notes in Biomathematics 36, Springer-Verlag,
Berlin, 1980 (not read; unverified). Which of statements 1 to 3 each work contains, and under
which hypotheses, has not been checked; the exact form above is this file's formulation. -/
theorem_wanted bernstein_algebra_peirce_decomposition [FiniteDimensional ℝ A]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (hB : ∀ x, mul (mul x x) (mul x x) = ω x ^ 2 • mul x x) :
    let U : A → Submodule ℝ A := fun e =>
      LinearMap.ker ω ⊓ LinearMap.ker (mul e - (1 / 2 : ℝ) • (LinearMap.id : A →ₗ[ℝ] A))
    let Z : A → Submodule ℝ A := fun e => LinearMap.ker ω ⊓ LinearMap.ker (mul e)
    (∀ e : A, (e ≠ 0 ∧ mul e e = e) ↔ ∃ x, ω x = 1 ∧ e = mul x x) ∧
    (∀ e : A, ω e = 1 → mul e e = e →
      U e ⊔ Z e = LinearMap.ker ω ∧
      U e ⊓ Z e = ⊥ ∧
      (∀ u ∈ U e, ∀ u' ∈ U e, mul u u' ∈ Z e) ∧
      (∀ u ∈ U e, ∀ z ∈ Z e, mul u z ∈ U e) ∧
      (∀ z ∈ Z e, ∀ z' ∈ Z e, mul z z' ∈ U e) ∧
      ∀ f : A, (ω f = 1 ∧ mul f f = f) ↔ ∃! u : A, u ∈ U e ∧ f = e + u + mul u u) ∧
    ∀ e f : A, ω e = 1 → mul e e = e → ω f = 1 → mul f f = f →
      Module.finrank ℝ (U e) = Module.finrank ℝ (U f) ∧
      Module.finrank ℝ (Z e) = Module.finrank ℝ (Z f)

/-- **Regular Bernstein algebra in Lyubich's sense.** Let $A$ be a real vector space with a
bilinear product $(x, y) \mapsto xy$ and a linear form $\omega \colon A \to \mathbb{R}$. A linear
form $\ell \colon A \to \mathbb{R}$ is invariant when $\ell(a^2) = \omega(a)\,\ell(a)$ for every
$a \in A$, where $a^2 = aa$. The algebra is regular when squares depend only on the values of the
invariant linear forms: $x^2 = y^2$ for all $x, y \in A$ such that $\ell(x) = \ell(y)$ for every
invariant linear form $\ell$.

Source: credited to Yu. I. Lyubich, *Mathematical Structures in Population Genetics*,
Biomathematics 22, Springer-Verlag, Berlin, 1992 (not read; unverified). Whether this is
Lyubich's exact definition has not been checked; the form above is this file's formulation. -/
def IsRegularBernstein (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y : A, (∀ ℓ : A →ₗ[ℝ] ℝ, (∀ a, ℓ (mul a a) = ω a * ℓ a) → ℓ x = ℓ y) →
    mul x x = mul y y

/-- **Lyubich's characterization of regular Bernstein algebras, as a statement to prove.**

Let $A$ be a real vector space with a bilinear product $(x, y) \mapsto xy$ and a linear form
$\omega \colon A \to \mathbb{R}$ making $A$ a commutative baric algebra: $xy = yx$ and
$\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and $\omega$ is not identically zero.
Assume the Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$ for every $x \in A$, where
$x^2 = xx$. Let $N = \ker \omega$, and for $e \in A$ let $U_e = \{u \in N : eu = \tfrac12 u\}$
and $Z_e = \{z \in N : ez = 0\}$. Call a linear form $\ell \colon A \to \mathbb{R}$ invariant
when $\ell(a^2) = \omega(a)\,\ell(a)$ for every $a \in A$, and call $A$ regular when $x^2 = y^2$
for all $x, y \in A$ such that $\ell(x) = \ell(y)$ for every invariant linear form $\ell$. Then
the following four statements hold.

1. (Invariant forms.) For every $e \in A$ with $\omega(e) = 1$ and $e^2 = e$, a linear form
   $\ell$ is invariant if and only if $\ell$ vanishes on $Z_e$ and $\ell(nm) = 0$ for all
   $n, m \in N$.
2. (Criterion at every idempotent.) $A$ is regular if and only if, for every $e \in A$ with
   $\omega(e) = 1$ and $e^2 = e$, one has $uz = 0$ for all $u \in U_e$ and $z \in Z_e$, and
   $zz' = 0$ for all $z, z' \in Z_e$.
3. (Criterion at one idempotent.) $A$ is regular if and only if there is an $e \in A$ with
   $\omega(e) = 1$ and $e^2 = e$ such that $az = 0$ for all $a \in A$ and $z \in Z_e$.
4. (Annihilating subspace.) $A$ is regular if and only if there is a linear subspace
   $K \subseteq N$ with $ak = 0$ for all $a \in A$ and $k \in K$ such that
   $xy - \tfrac12 \bigl(\omega(y)\, x + \omega(x)\, y\bigr) \in K$ for all $x, y \in A$.

Source: credited to Yu. I. Lyubich, *Mathematical Structures in Population Genetics*,
Biomathematics 22, Springer-Verlag, Berlin, 1992 (not read; unverified). Which of statements 1
to 4 that work contains, and under which hypotheses, has not been checked; the exact form above
is this file's formulation. -/
theorem_wanted isRegularBernstein_characterization
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (hB : ∀ x, mul (mul x x) (mul x x) = ω x ^ 2 • mul x x) :
    let U : A → Submodule ℝ A := fun e =>
      LinearMap.ker ω ⊓ LinearMap.ker (mul e - (1 / 2 : ℝ) • (LinearMap.id : A →ₗ[ℝ] A))
    let Z : A → Submodule ℝ A := fun e => LinearMap.ker ω ⊓ LinearMap.ker (mul e)
    (∀ e : A, ω e = 1 → mul e e = e → ∀ ℓ : A →ₗ[ℝ] ℝ,
      (∀ a, ℓ (mul a a) = ω a * ℓ a) ↔
        (∀ z ∈ Z e, ℓ z = 0) ∧
          ∀ n ∈ LinearMap.ker ω, ∀ m ∈ LinearMap.ker ω, ℓ (mul n m) = 0) ∧
    (IsRegularBernstein mul ω ↔
      ∀ e : A, ω e = 1 → mul e e = e →
        (∀ u ∈ U e, ∀ z ∈ Z e, mul u z = 0) ∧
          ∀ z ∈ Z e, ∀ z' ∈ Z e, mul z z' = 0) ∧
    (IsRegularBernstein mul ω ↔
      ∃ e : A, ω e = 1 ∧ mul e e = e ∧ ∀ a : A, ∀ z ∈ Z e, mul a z = 0) ∧
    (IsRegularBernstein mul ω ↔
      ∃ K : Submodule ℝ A, K ≤ LinearMap.ker ω ∧ (∀ a : A, ∀ k ∈ K, mul a k = 0) ∧
        ∀ x y : A, mul x y - (1 / 2 : ℝ) • (ω y • x + ω x • y) ∈ K)

/-- **Classification of three-dimensional Bernstein algebras, as a statement to prove.**

Let $A$ be a real vector space of dimension $3$ with a bilinear product $(x, y) \mapsto xy$ and
a linear form $\omega \colon A \to \mathbb{R}$ making $A$ a commutative baric algebra: $xy = yx$
and $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and $\omega$ is not identically
zero. Assume the Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$ for every $x \in A$, where
$x^2 = xx$. Then there are linearly independent $e, u, z \in A$ with $\omega(e) = 1$,
$\omega(u) = \omega(z) = 0$ and $e^2 = e$ whose remaining products, the others following by
commutativity, are given by one of the following six tables.

1. $eu = \tfrac12 u$, $ez = \tfrac12 z$, $u^2 = 0$, $uz = 0$, $z^2 = 0$.
2. $eu = 0$, $ez = 0$, $u^2 = 0$, $uz = 0$, $z^2 = 0$.
3. $eu = \tfrac12 u$, $ez = 0$, $u^2 = z$, $uz = 0$, $z^2 = 0$.
4. $eu = \tfrac12 u$, $ez = 0$, $u^2 = 0$, $uz = 0$, $z^2 = 0$.
5. $eu = \tfrac12 u$, $ez = 0$, $u^2 = 0$, $uz = 0$, $z^2 = u$.
6. $eu = \tfrac12 u$, $ez = 0$, $u^2 = 0$, $uz = u$, $z^2 = 0$.

Source: credited to P. Holgate, *Genetic algebras satisfying Bernstein's stationarity
principle*, J. London Math. Soc. (2) 9 (1975), 613–623 (not read; unverified), and to
A. Wörz-Busekros, *Algebras in Genetics*, Lecture Notes in Biomathematics 36, Springer-Verlag,
Berlin, 1980 (not read; unverified). Whether these works classify over the real or the complex
numbers, and whether they use these six tables, has not been checked; the statement above, over
the real numbers, is this file's formulation. -/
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

/-- **Train algebra.** Let $A$ be a real vector space with a bilinear product
$(x, y) \mapsto xy$, not assumed associative, and a linear form $\omega \colon A \to \mathbb{R}$.
The principal powers of $x \in A$ are $x^1 = x$ and $x^{k+1} = x^k x$ for $k \ge 1$. The train
condition asks for an integer $r \ge 0$ and real numbers $\gamma_0, \dots, \gamma_{r-1}$ such
that every $x \in A$ satisfies
$$x^{r+1} + \sum_{i=0}^{r-1} \gamma_i\, \omega(x)^{r-i}\, x^{i+1} = 0,$$
an equation whose coefficients depend on $x$ only through $\omega(x)$; for $r = 0$ the sum is
empty.

Source: the notion of a train algebra is credited to I. M. H. Etherington, *Genetic algebras*,
Proc. Roy. Soc. Edinburgh 59 (1939), 242–258 (not read; unverified). Whether that work states
the condition in this form has not been checked; the form above is this file's formulation. -/
def IsTrain (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  ∃ (r : ℕ) (γ : ℕ → ℝ), ∀ x : A,
    let xPow : ℕ → A := fun k => (fun y : A => mul y x)^[k] x
    xPow r + ∑ i ∈ Finset.range r, (γ i * ω x ^ (r - i)) • xPow i = 0

/-- **Special train algebra.** Let $A$ be a real vector space with a bilinear product
$(x, y) \mapsto xy$ and a linear form $\omega \colon A \to \mathbb{R}$, and let
$N = \ker \omega$. The principal powers of $N$ are the linear subspaces $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{ab : a \in N^k, \ b \in N\}$ for $k \ge 1$. The special train
condition asks that $N^{m+1} = 0$ for some integer $m \ge 0$, and that every principal power be
closed under multiplication on the left by $A$: $aw \in N^{k+1}$ for every integer $k \ge 0$,
every $a \in A$ and every $w \in N^{k+1}$.

Source: the notion of a special train algebra is credited to I. M. H. Etherington, *Genetic
algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258 (not read; unverified). Whether the
notion is introduced there or in a later work of Etherington, and in this form, has not been
checked; the form above is this file's formulation. -/
def IsSpecialTrain (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  let NPow : ℕ → Submodule ℝ A := fun k =>
    (fun P : Submodule ℝ A => Submodule.map₂ mul P (LinearMap.ker ω))^[k] (LinearMap.ker ω)
  (∃ m : ℕ, NPow m = ⊥) ∧ ∀ k : ℕ, ∀ a : A, ∀ x ∈ NPow k, mul a x ∈ NPow k

/-- **Genetic algebra in Schafer's sense.** Let $A$ be a finite-dimensional real vector space
with a bilinear product $(x, y) \mapsto xy$ and a linear form $\omega \colon A \to \mathbb{R}$,
and for $a \in A$ let $L_a \colon A \to A$ be the multiplication operator $L_a(b) = ab$. The
genetic condition asks that for every integer $k \ge 0$, all
$x_1, \dots, x_k, y_1, \dots, y_k \in A$ with $\omega(x_i) = \omega(y_i)$ for every $i$, and
every polynomial $f$ in $k$ noncommuting variables with real coefficients, the linear operators
$f(L_{x_1}, \dots, L_{x_k})$ and $f(L_{y_1}, \dots, L_{y_k})$ on $A$ have the same
characteristic polynomial.

Source: credited to R. D. Schafer, *Structure of genetic algebras*, Amer. J. Math. 71 (1949),
121–135 (not read; unverified). Whether this is Schafer's exact formulation has not been
checked; the form above is this file's formulation. -/
def IsGenetic [FiniteDimensional ℝ A] (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  ∀ (k : ℕ) (x y : Fin k → A), (∀ i, ω (x i) = ω (y i)) → ∀ f : FreeAlgebra ℝ (Fin k),
    LinearMap.charpoly (FreeAlgebra.lift ℝ (fun i => (mul (x i) : Module.End ℝ A)) f) =
      LinearMap.charpoly (FreeAlgebra.lift ℝ (fun i => (mul (y i) : Module.End ℝ A)) f)

/-- **Commutative duplicate.** Let $A$ and $D$ be real vector spaces, let $A$ carry a bilinear
product $(a, b) \mapsto ab$ and $D$ a bilinear product $(s, t) \mapsto s \cdot t$, and let
$(a, b) \mapsto a \circ b$ be a bilinear map from $A \times A$ to $D$. Write $\dim$ for the
dimension of a real vector space, taken to be $0$ for an infinite-dimensional one. The map
$\circ$ exhibits $D$ as the commutative duplicate of $A$ when the following four conditions
hold.

1. $a \circ b = b \circ a$ for all $a, b \in A$.
2. The elements $a \circ b$ with $a, b \in A$ span $D$.
3. $2 \dim D = \dim A \,(\dim A + 1)$.
4. $(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all $a, b, c, d \in A$.

Source: the duplicate of an algebra is credited to I. M. H. Etherington, *Genetic algebras*,
Proc. Roy. Soc. Edinburgh 59 (1939), 242–258 (not read; unverified); whether it is introduced
there or in a later work of Etherington has not been checked. Describing the duplicate by
conditions 1 to 3, in place of the symmetric square of $A$, is this file's formulation. -/
structure IsCommDuplicate {D : Type*} [AddCommGroup D] [Module ℝ D]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (mulD : D →ₗ[ℝ] D →ₗ[ℝ] D) (dup : A →ₗ[ℝ] A →ₗ[ℝ] D) :
    Prop where
  /-- **Symmetry.** The bilinear map is symmetric: $a \circ b = b \circ a$ for all
  $a, b \in A$.

  Source: derived here. -/
  symm : ∀ a b, dup a b = dup b a
  /-- **Spanning.** The elements $a \circ b$ with $a, b \in A$ span $D$.

  Source: derived here. -/
  span_eq_top : Submodule.map₂ dup ⊤ ⊤ = ⊤
  /-- **Dimension of the duplicate.** $2 \dim D = \dim A \,(\dim A + 1)$, where the dimension of
  an infinite-dimensional real vector space is taken to be $0$.

  Source: derived here. -/
  finrank_eq : 2 * Module.finrank ℝ D = Module.finrank ℝ A * (Module.finrank ℝ A + 1)
  /-- **Duplicate product.** $(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all
  $a, b, c, d \in A$.

  Source: the product of the duplicate is credited to I. M. H. Etherington, *Genetic algebras*,
  Proc. Roy. Soc. Edinburgh 59 (1939), 242–258 (not read; unverified). -/
  mul_apply : ∀ a b c d, mulD (dup a b) (dup c d) = dup (mul a b) (mul c d)

/-- **Special train algebras are genetic, and genetic algebras are train algebras, as a
statement to prove.**

Let $A$ be a finite-dimensional real vector space with a bilinear product $(x, y) \mapsto xy$
and a linear form $\omega \colon A \to \mathbb{R}$ making $A$ a commutative baric algebra:
$xy = yx$ and $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and $\omega$ is not
identically zero. Consider the following three conditions on $A$.

- (Special train.) With $N = \ker \omega$, $N^1 = N$ and
  $N^{k+1} = \operatorname{span}\{ab : a \in N^k, \ b \in N\}$ for $k \ge 1$: $N^{m+1} = 0$ for
  some integer $m \ge 0$, and $aw \in N^{k+1}$ for every integer $k \ge 0$, every $a \in A$ and
  every $w \in N^{k+1}$.
- (Genetic.) With $L_a(b) = ab$: for every integer $k \ge 0$, all
  $x_1, \dots, x_k, y_1, \dots, y_k \in A$ with $\omega(x_i) = \omega(y_i)$ for every $i$, and
  every polynomial $f$ in $k$ noncommuting variables with real coefficients, the operators
  $f(L_{x_1}, \dots, L_{x_k})$ and $f(L_{y_1}, \dots, L_{y_k})$ on $A$ have the same
  characteristic polynomial.
- (Train.) With the principal powers $x^1 = x$ and $x^{k+1} = x^k x$: there are an integer
  $r \ge 0$ and real numbers $\gamma_0, \dots, \gamma_{r-1}$ such that
  $x^{r+1} + \sum_{i=0}^{r-1} \gamma_i\, \omega(x)^{r-i}\, x^{i+1} = 0$ for every $x \in A$.

Then the special train condition implies the genetic condition, and the genetic condition
implies the train condition.

Source: credited to I. M. H. Etherington, *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59
(1939), 242–258 (not read; unverified), and to R. D. Schafer, *Structure of genetic algebras*,
Amer. J. Math. 71 (1949), 121–135 (not read; unverified). Which implication each work contains,
and under which hypotheses, has not been checked; the exact form above is this file's
formulation. -/
theorem_wanted isGenetic_of_isSpecialTrain_and_isTrain_of_isGenetic [FiniteDimensional ℝ A]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω) :
    (IsSpecialTrain mul ω → IsGenetic mul ω) ∧ (IsGenetic mul ω → IsTrain mul ω)

/-- **Duplication preserves genetic algebras, as a statement to prove.**

Let $A$ and $D$ be finite-dimensional real vector spaces. Let $A$ carry a bilinear product
$(a, b) \mapsto ab$ and a linear form $\omega$ making $A$ a commutative baric algebra: $ab = ba$
and $\omega(ab) = \omega(a)\,\omega(b)$ for all $a, b \in A$, and $\omega$ is not identically
zero. Let $D$ carry a bilinear product $(s, t) \mapsto s \cdot t$, and let
$(a, b) \mapsto a \circ b$ be a bilinear map from $A \times A$ to $D$ exhibiting $D$ as the
commutative duplicate of $A$: $a \circ b = b \circ a$ for all $a, b$; the elements $a \circ b$
span $D$; $2 \dim D = \dim A \,(\dim A + 1)$; and
$(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all $a, b, c, d$. Let $\omega_D$ be a
linear form on $D$ with $\omega_D(a \circ b) = \omega(a)\,\omega(b)$ for all $a, b \in A$. Call
an algebra $B$ with a linear form $\beta$ and multiplication operators $L_b(c) = bc$ genetic
when, for every integer $k \ge 0$, all $x_1, \dots, x_k, y_1, \dots, y_k \in B$ with
$\beta(x_i) = \beta(y_i)$ for every $i$, and every polynomial $f$ in $k$ noncommuting variables
with real coefficients, the operators $f(L_{x_1}, \dots, L_{x_k})$ and
$f(L_{y_1}, \dots, L_{y_k})$ on $B$ have the same characteristic polynomial. Then:

1. $D$, with the product $\cdot$, is a commutative baric algebra with weight $\omega_D$;
2. if $A$ with $\omega$ is genetic, then $D$ with $\omega_D$ is genetic.

Source: credited to I. M. H. Etherington, *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59
(1939), 242–258 (not read; unverified), for the duplicate, and to R. D. Schafer, *Structure of
genetic algebras*, Amer. J. Math. 71 (1949), 121–135 (not read; unverified), for genetic
algebras. Whether either work states this result has not been checked; the exact form above is
this file's formulation. -/
theorem_wanted isCommBaric_and_isGenetic_of_isCommDuplicate [FiniteDimensional ℝ A]
    {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (mulD : D →ₗ[ℝ] D →ₗ[ℝ] D) (dup : A →ₗ[ℝ] A →ₗ[ℝ] D) (hdup : IsCommDuplicate mul mulD dup)
    (ωD : D →ₗ[ℝ] ℝ) (hωD : ∀ a b, ωD (dup a b) = ω a * ω b) :
    IsCommBaric mulD ωD ∧ (IsGenetic mul ω → IsGenetic mulD ωD)

/-- **Duplication does not preserve special train algebras, as a statement to prove.**

Call an algebra $B$, a real vector space with a bilinear product $(b, c) \mapsto bc$, special
train for a linear form $\beta$ on $B$ when, with $N = \ker \beta$, $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{bc : b \in N^k, \ c \in N\}$ for $k \ge 1$, one has
$N^{m+1} = 0$ for some integer $m \ge 0$ and $bw \in N^{k+1}$ for every integer $k \ge 0$, every
$b \in B$ and every $w \in N^{k+1}$. Write $\dim$ for the dimension of a real vector space, taken
to be $0$ for an infinite-dimensional one. The following assertion is false. For all real vector
spaces $G$ and $Z$ with $G$ finite-dimensional, every bilinear product $(a, b) \mapsto ab$ and
linear form $\omega$ on $G$, every bilinear product $(s, t) \mapsto s \cdot t$ and linear form
$\omega_Z$ on $Z$, and every bilinear map $(a, b) \mapsto a \circ b$ from $G \times G$ to $Z$,
if the following four conditions hold, then $Z$ with the product $\cdot$ is special train for
$\omega_Z$:

1. $G$ is a commutative baric algebra with weight $\omega$: $ab = ba$ and
   $\omega(ab) = \omega(a)\,\omega(b)$ for all $a, b \in G$, and $\omega$ is not identically
   zero;
2. $G$ is special train for $\omega$;
3. $\circ$ exhibits $Z$ as the commutative duplicate of $G$: $a \circ b = b \circ a$ for all
   $a, b$; the elements $a \circ b$ span $Z$; $2 \dim Z = \dim G \,(\dim G + 1)$; and
   $(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all $a, b, c, d \in G$;
4. $\omega_Z(a \circ b) = \omega(a)\,\omega(b)$ for all $a, b \in G$.

Source: the duplicate and special train algebras are credited to I. M. H. Etherington, *Genetic
algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258 (not read; unverified). No work stating
this negative result has been checked; the exact form above is this file's formulation. -/
theorem_wanted not_isSpecialTrain_of_isCommDuplicate :
    ¬ ∀ (G Z : Type) [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
      [AddCommGroup Z] [Module ℝ Z] (mul : G →ₗ[ℝ] G →ₗ[ℝ] G) (ω : G →ₗ[ℝ] ℝ)
      (mulD : Z →ₗ[ℝ] Z →ₗ[ℝ] Z) (dup : G →ₗ[ℝ] G →ₗ[ℝ] Z) (ωD : Z →ₗ[ℝ] ℝ),
      IsCommBaric mul ω → IsSpecialTrain mul ω → IsCommDuplicate mul mulD dup →
        (∀ a b, ωD (dup a b) = ω a * ω b) → IsSpecialTrain mulD ωD

/-- **The gametic and zygotic algebras of a diploid locus are special train algebras, as a
statement to prove.**

Let $A$ be a real vector space with a linear form $\omega$ that is not identically zero, and give
$A$ the product of the gametic algebra of a diploid autosomal locus with Mendelian segregation,
$$xy = \tfrac12 \bigl(\omega(y)\, x + \omega(x)\, y\bigr).$$
Let $D$, the zygotic algebra, be a real vector space with a bilinear product
$(s, t) \mapsto s \cdot t$ and a linear form $\omega_D$, and let $(a, b) \mapsto a \circ b$ be a
bilinear map from $A \times A$ to $D$ exhibiting $D$ as the commutative duplicate of $A$:
$a \circ b = b \circ a$ for all $a, b$; the elements $a \circ b$ span $D$;
$2 \dim D = \dim A \,(\dim A + 1)$, where the dimension of an infinite-dimensional real vector
space is taken to be $0$; and $(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all
$a, b, c, d \in A$. Assume $\omega_D(a \circ b) = \omega(a)\,\omega(b)$ for all $a, b \in A$.
Call an algebra $B$ with a linear form $\beta$ a commutative baric algebra when its product is
commutative and $\beta$ is multiplicative and not identically zero, and call it special train
when, with $N = \ker \beta$, $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{bc : b \in N^k, \ c \in N\}$ for $k \ge 1$, one has
$N^{m+1} = 0$ for some integer $m \ge 0$ and $bw \in N^{k+1}$ for every integer $k \ge 0$, every
$b \in B$ and every $w \in N^{k+1}$. Then:

1. $A$ is a commutative baric algebra with weight $\omega$ and is special train for $\omega$,
   and $x^2 = \omega(x)\, x$ for every $x \in A$;
2. $D$, with the product $\cdot$, is a commutative baric algebra with weight $\omega_D$ and is
   special train for $\omega_D$;
3. every $s \in D$ satisfies the train equation $(s \cdot s) \cdot s = \omega_D(s)\,(s \cdot s)$
   and the Bernstein identity $(s \cdot s) \cdot (s \cdot s) = \omega_D(s)^2\,(s \cdot s)$.

Source: credited to I. M. H. Etherington, *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59
(1939), 242–258 (not read; unverified). Which of statements 1 to 3 that work contains, and under
which hypotheses, has not been checked; the exact form above is this file's formulation. -/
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

/-- **The gametic algebra of two linked loci is a special train algebra, as a statement to
prove.**

Let $I_1$ and $I_2$ be nonempty finite sets, the alleles at two linked autosomal loci, and let
$r \in \mathbb{R}$ be the recombination fraction. A gamete is a pair $g = (g_1, g_2)$ with
$g_1 \in I_1$ and $g_2 \in I_2$. Let $V$ be the real vector space of real functions on gametes,
with weight $\omega(x) = \sum_g x(g)$, and for $x \in V$ let
$x^{(1)}(i) = \sum_{j \in I_2} x(i, j)$ and $x^{(2)}(j) = \sum_{i \in I_1} x(i, j)$ be its two
marginals. For $x, y \in V$ define $x \ast y \in V$ by
$$(x \ast y)(g) = \tfrac{1 - r}{2} \bigl(x(g)\, \omega(y) + \omega(x)\, y(g)\bigr)
  + \tfrac{r}{2} \bigl(x^{(1)}(g_1)\, y^{(2)}(g_2) + y^{(1)}(g_1)\, x^{(2)}(g_2)\bigr).$$
Let $N = \ker \omega$, $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{a \ast b : a \in N^k, \ b \in N\}$ for $k \ge 1$. Then:

1. the map $(x, y) \mapsto x \ast y$ is bilinear;
2. with this product, $V$ is a commutative baric algebra with weight $\omega$, that is,
   $x \ast y = y \ast x$ and $\omega(x \ast y) = \omega(x)\,\omega(y)$ for all $x, y \in V$ and
   $\omega$ is not identically zero;
3. $V$ is special train: $N^{m+1} = 0$ for some integer $m \ge 0$, and $a \ast w \in N^{k+1}$
   for every integer $k \ge 0$, every $a \in V$ and every $w \in N^{k+1}$;
4. $N^3 = 0$;
5. $a \ast z = \tfrac{1 - r}{2}\, z$ for every $a \in V$ with $\omega(a) = 1$ and every
   $z \in N^2$;
6. (Linkage disequilibrium.) If $r \ne 0$, then $z \in V$ lies in $N^2$ if and only if both
   marginals of $z$ vanish: $\sum_j z(i, j) = 0$ for every $i \in I_1$ and
   $\sum_i z(i, j) = 0$ for every $j \in I_2$.

Source: the gametic algebra of linked loci and special train algebras are credited to
I. M. H. Etherington, *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258
(not read; unverified). Whether that work treats two linked loci, and which of statements 1 to
6 any work contains, has not been checked; the exact form above is this file's formulation. -/
theorem_wanted isSpecialTrain_twoLocus_gametic {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (r : ℝ) :
    let gameticMul : (ι₁ × ι₂ → ℝ) → (ι₁ × ι₂ → ℝ) → ι₁ × ι₂ → ℝ := fun x y g =>
      (1 - r) / 2 * (x g * (∑ h, y h) + (∑ h, x h) * y g) +
        r / 2 * ((∑ j, x (g.1, j)) * (∑ i, y (i, g.2)) + (∑ j, y (g.1, j)) * (∑ i, x (i, g.2)))
    (∃ mul : (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ),
      ∀ x y, mul x y = gameticMul x y) ∧
    ∀ (mul : (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ))
      (ω : (ι₁ × ι₂ → ℝ) →ₗ[ℝ] ℝ),
      (∀ x y, mul x y = gameticMul x y) → (∀ x, ω x = ∑ g, x g) →
      let NPow : ℕ → Submodule ℝ (ι₁ × ι₂ → ℝ) := fun k =>
        (fun P : Submodule ℝ (ι₁ × ι₂ → ℝ) => Submodule.map₂ mul P (LinearMap.ker ω))^[k]
          (LinearMap.ker ω)
      IsCommBaric mul ω ∧ IsSpecialTrain mul ω ∧
        NPow 2 = ⊥ ∧
        (∀ a, ω a = 1 → ∀ z ∈ NPow 1, mul a z = ((1 - r) / 2) • z) ∧
        (r ≠ 0 → ∀ z : ι₁ × ι₂ → ℝ, z ∈ NPow 1 ↔
          (∀ i, ∑ j, z (i, j) = 0) ∧ ∀ j, ∑ i, z (i, j) = 0)

/-- **Gametic algebras of autopolyploids are special train algebras, as a statement to prove.**

Let $m \ge 0$ be an integer, and consider a locus of a $2m$-ploid organism with two alleles
under random chromosome segregation: a gamete carries $m$ chromosomes, and gamete
$k \in \{0, \dots, m\}$ carries $k$ copies of the first allele. Let $V = \mathbb{R}^{m+1}$, with
coordinates indexed by $\{0, \dots, m\}$, and weight $\omega(x) = \sum_{k=0}^m x_k$. For
$x, y \in V$ define $x \ast y \in V$ by
$$(x \ast y)_k = \sum_{i=0}^m \sum_{j=0}^m x_i\, y_j\,
  \frac{\binom{i + j}{k} \binom{2m - i - j}{m - k}}{\binom{2m}{m}},$$
where $\binom{a}{b} = 0$ when $b > a$. Let $N = \ker \omega$, $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{a \ast b : a \in N^k, \ b \in N\}$ for $k \ge 1$. Then:

1. the map $(x, y) \mapsto x \ast y$ is bilinear;
2. with this product, $V$ is a commutative baric algebra with weight $\omega$, that is,
   $x \ast y = y \ast x$ and $\omega(x \ast y) = \omega(x)\,\omega(y)$ for all $x, y \in V$ and
   $\omega$ is not identically zero;
3. $V$ is special train: $N^{n+1} = 0$ for some integer $n \ge 0$, and $a \ast w \in N^{k+1}$
   for every integer $k \ge 0$, every $a \in V$ and every $w \in N^{k+1}$;
4. $N^{m+1} = 0$;
5. $\dim N^{k+1} = m - k$ for every integer $k$ with $0 \le k \le m$.

Source: credited to H. Gonshor, *Special train algebras arising in genetics*, Proc. Edinburgh
Math. Soc. (2) 12 (1960), 41–53 (not read; unverified). Which of statements 1 to 5 that work
contains, and under which hypotheses, has not been checked; the exact form above is this file's
formulation. -/
theorem_wanted isSpecialTrain_polyploid_gametic (m : ℕ) :
    let gameticMul : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun x y k =>
      ∑ i, ∑ j, x i * y j *
        (((((i : ℕ) + (j : ℕ)).choose (k : ℕ) *
            (2 * m - ((i : ℕ) + (j : ℕ))).choose (m - (k : ℕ)) : ℕ) : ℝ) /
          ((2 * m).choose m : ℝ))
    (∃ mul : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ),
      ∀ x y, mul x y = gameticMul x y) ∧
    ∀ (mul : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
      (ω : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ),
      (∀ x y, mul x y = gameticMul x y) → (∀ x, ω x = ∑ k, x k) →
      let NPow : ℕ → Submodule ℝ (Fin (m + 1) → ℝ) := fun k =>
        (fun P : Submodule ℝ (Fin (m + 1) → ℝ) => Submodule.map₂ mul P (LinearMap.ker ω))^[k]
          (LinearMap.ker ω)
      IsCommBaric mul ω ∧ IsSpecialTrain mul ω ∧
        NPow m = ⊥ ∧
        ∀ k : ℕ, k ≤ m → Module.finrank ℝ (NPow k) = m - k

end WantedExt.Biology.AlgebraicPopulationGeneticsWanted
