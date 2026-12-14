# Finite-dimensional reduction and approximate inverse for Chebyshev operators

Extending a finite-dimensional Galerkin Jacobian $DF_N(\hat{x})$ and its approximate inverse $A_N$ diagonally on the high-frequency tail defines an injective linear operator $A$ and splits $DT(\hat{x} + x_1) x_2$ into a finite matrix defect $(I - A A^\dagger) x_2$ plus an analytic tail perturbation.

**Theorem (van den Berg–Sheombarsing, Section 3.3).** Let $X_\nu := \mathbb{R} \times \prod_{i=1}^m \ell^1_{(\nu_i, n)}$ ($\nu_i > 1$) be the domain-decomposed Chebyshev sequence space with Galerkin truncation projection $\Pi_N : X_\nu \to X_\nu^N$ at truncation sizes $N = (N_1, \dots, N_m) \in \mathbb{N}^m$, let $F_N := \Pi_N F|_{X_\nu^N}$ be the finite-dimensional reduction of the Chebyshev zero-finding map $F$, let $\hat{x} = (\hat{\omega}, \hat{a}_1, \dots, \hat{a}_m) \in X_\nu^N$ ($\hat{\omega} > 0$) be a numerical approximate zero of $F_N$, and let $A_N$ be an injective finite-dimensional approximate inverse of $DF_N(\hat{x})$.

Define the approximate derivative $A^\dagger$ and approximate inverse $A$ by acting as $DF_N(\hat{x}) \Pi_N$ and $A_N \Pi_N$ on modes $0 \le k < N_i$ (and on the scalar frequency component $\Pi_0$), and diagonally on the tail $k \ge N_i$ via

$$
(\Pi_i A^\dagger(x))_k := \hat{\omega} k (\Pi_i(x))_k, \qquad (\Pi_i A(x))_k := \frac{1}{\hat{\omega} k} (\Pi_i(x))_k \qquad (1 \le i \le m, \; k \ge N_i).
$$

Then:

1. **Injectivity and zero equivalence (Remark 3 and Proposition 5):** The operator $A$ is injective, so the Newton-like operator $T(x) := x - A F(x)$ satisfies $T(x) = x$ if and only if $F(x) = 0$.
2. **Defect-and-tail derivative splitting:** For every $r > 0$ and all $x_1, x_2 \in B_r(0) \subset X_\nu$,

$$
DT(\hat{x} + x_1) x_2 = \left( I - A \, DF(\hat{x} + x_1) \right) x_2 = \left( I - A A^\dagger \right) x_2 - A \left( DF(\hat{x} + x_1) - A^\dagger \right) x_2,
$$

where $(I - A A^\dagger)$ vanishes identically on all tail modes $k \ge N_i$ and reduces on $X_\nu^N$ to the finite matrix $I_N - A_N DF_N(\hat{x})$.

## Depends on

- [Newton-like fixed-point operator and radii polynomials](newton-like-operator-and-radii-polynomial.md)
- [Weighted Chebyshev Banach algebra l^1_nu](weighted-chebyshev-banach-algebra-l1-nu.md)

## Proof depends on

- [Newton-like fixed-point operator and radii polynomials](newton-like-operator-and-radii-polynomial.md)
- [Weighted Chebyshev Banach algebra l^1_nu](weighted-chebyshev-banach-algebra-l1-nu.md)

## Sources

- J. B. van den Berg and R. Sheombarsing, *Rigorous numerics for ODEs using Chebyshev series and domain decomposition*, J. Comput. Dyn. 8(3) (2021), 353–401, Sections 3.2–3.3, Definitions 2–5, Remark 3, Proposition 5, and the derivative splitting identity, [DOI:10.3934/jcd.2021015](https://doi.org/10.3934/jcd.2021015).
