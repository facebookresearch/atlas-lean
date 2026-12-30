# The modular polynomial detects cyclic isogenies

Over an algebraically closed field whose characteristic does not divide $N$, the classical modular polynomial $\Phi_N$ vanishes at a pair of $j$-invariants exactly when the curves are related by a cyclic isogeny of degree $N$.

Let $N>1$ be an integer and let $\Phi_N(X,Y)\in\mathbb{Z}[X,Y]$ be the classical modular polynomial of level $N$: the minimal polynomial of $j(N\tau)$ over $\mathbb{C}(j(\tau))$, where $j(\tau)$ is the analytic [modular $j$-function](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/level-nalgebra/j-function.md) $E_4^3/\Delta$ on the upper half-plane; it has integer coefficients and is symmetric, $\Phi_N(X,Y)=\Phi_N(Y,X)$. Below, $j(E)$ denotes the algebraic $j$-invariant of an elliptic curve $E$, into which $\Phi_N$ is substituted as a polynomial with integer coefficients. Let $k$ be an algebraically closed field whose characteristic does not divide $N$, and let $E_1$, $E_2$ be elliptic curves over $k$. Then

$$
\Phi_N\bigl(j(E_1),j(E_2)\bigr)=0
$$

if and only if there is a [cyclic isogeny](../isogeny-chains-and-supersingular-graphs/cyclic-isogeny.md) $E_1\to E_2$ of degree $N$. For $N=\ell$ prime, $\Phi_\ell(j(E_1),Y)$ has degree $\ell+1$ in $Y$, and its roots, counted with multiplicity, correspond to the $\ell+1$ subgroups of order $\ell$ of $E_1$.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)
- [Cyclic isogeny](../isogeny-chains-and-supersingular-graphs/cyclic-isogeny.md)
- [The degree of an isogeny](degree.md)
- [The algebraic $j$-invariant over a field](../../frey-curves-and-modularity/torsion-and-irreducibility/j-invariant-over-a-field.md)
- [The modular $j$-function](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/level-nalgebra/j-function.md)

## Proof depends on

- [The separable quotient by a finite subgroup](separable-isogeny-with-prescribed-kernel.md)
- A change of variables between elliptic Weierstrass models with the same $j$-invariant over a separably closed field (`WeierstrassCurve.exists_variableChange_of_j_eq`)
- [Counting subgroups of prime-power order in the torsion of an elliptic curve](../isogeny-chains-and-supersingular-graphs/number-of-cyclic-subgroups-of-prime-power-torsion.md), for subgroups of order $\ell$
- [Complex uniformization of elliptic curves](../../faltings-height-of-elliptic-curves/complex-uniformization.md)
- [The $j$-invariant of the lattice $\mathbb Z+\mathbb Z\tau$ equals $j(\tau)$](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/surjectivity-of-the-modular-j-function/j-invariant-of-tau-eq-j-function.md)
- [The standard lattice model for a complex elliptic curve with a cyclic subgroup of order $N$](../../../../NumberTheory/arithmetic-geometry/heegner-points-on-x0-n/cyclic-pair-isomorphic-to-standard-pair.md)
- [Invariance of the standard cyclic pair under $\Gamma_0(N)$](../../../../NumberTheory/arithmetic-geometry/heegner-points-on-x0-n/gamma0-preserves-standard-cyclic-pair.md)
- [Right cosets of $\Gamma_0(N)$ and primitive triangular representatives of determinant $N$](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/the-modular-polynomial/gamma0-right-cosets-equiv.md)
- [The normal form of $j(N\gamma\tau)$](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-functions/exists-j-function-hecke-diag-matrix-smul.md)
- [The representatives at prime level](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/coset-representatives-for-the-modular-polynomial/modular-polynomial-reps-prime.md)
- [Existence](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/symmetry/exists-modular-polynomial-data-eval-symm.md) and [uniqueness](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/symmetry/eq-of-prime.md) of prime-level modular polynomial data
- [The coset product for prime-level modular polynomial data](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-functions/map-eval-j-function-eq-prod.md)

## Expansion

- The coset product for the classical $\Phi_N$ at general level, including integrality, symmetry and agreement with the $q$-expansion definition at prime level.
- For fixed $E_\tau=\mathbb C/(\mathbb Z+\mathbb Z\tau)$, the bijection between right cosets $\Gamma_0(N)\gamma$ in $\mathrm{SL}_2(\mathbb Z)$ and cyclic subgroups $C\subset E_\tau$ of order $N$ with $j(E_\tau/C)=j(N\gamma\tau)$, including the algebraic interpretation of the standard torus quotient (`UpperHalfPlane.level_n_cyclic_complex_torus_quotient` in `library/MathlibExt/NumberTheory/LevelNComplexTorusQuotient.lean`).
- Characteristic-zero transfer by the Lefschetz principle and Igusa's reduction theorem for $X_0(N)$ at $p\nmid N$ (Sutherland, Lecture 20, Theorem 20.4). At prime level the factorisation must count each subgroup once, even when several quotients are isomorphic.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Fall 2023, [Lecture 20: The Hilbert class polynomial](https://math.mit.edu/classes/18.783/2023/LectureNotes20.pdf), Lemma 20.2, Theorems 20.3, 20.4 and 20.7, Remarks 20.5 and 20.6.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 25, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch25.pdf) (numbering of the extended version), Section 25.2, the paragraph on the modular polynomial (cited only for the geometric statement over an algebraically closed field).
- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2022, [Lecture 22: Isogeny volcanoes](https://math.mit.edu/classes/18.783/2022/LectureNotes22.pdf), opening paragraph and Definition 22.1 (roots of $\Phi_\ell(j,Y)$ and subgroups of order $\ell$).
