# Radii polynomial fixed-point enclosure theorem

If there exists a radius $r > 0$ at which every radii polynomial $p_j(r, \nu)$ is strictly negative, then the Newton-like operator $T(x) = x - A F(x)$ is a contraction on the closed ball $B_{\bar{x}}(r)$ and $F$ possesses a unique exact zero inside $B_{\bar{x}}(r)$.

**Theorem (Hungria–Lessard–Mireles James, Propositions 1 and 2).** Fix an exponential decay rate $\nu \ge 1$, let $X = X_\nu^{k_1, k_2} = \mathbb{R}^{k_1} \times (\ell^1_\nu)^{k_2}$, let $T(x) = x - A F(x)$ be the Newton-like operator associated with an injective linear smoothing operator $A$ and an approximate zero $\bar{x} \in X$, and let $Y$, $Z(r)$ satisfy the componentwise bounds (3.7) with corresponding radii polynomials $p_j(r, \nu)$ ($j = 1, \dots, k_1 + k_2$).

1. **Norm contraction criterion (Proposition 1):** If $\|Y\|_X + \|Z(r)\|_X < r$ for some $r > 0$, then $T : B_{\bar{x}}(r) \to B_{\bar{x}}(r)$ is a contraction with contraction constant $\kappa := \|Z(r)\|_X / r < 1$, and there exists a unique $\tilde{x} \in B_{\bar{x}}(r)$ such that $F(\tilde{x}) = 0$.
2. **Radii-polynomial interval of existence and uniqueness (Proposition 2):** Define

$$
\mathcal{I}(\nu) := \bigcap_{j=1}^{k_1 + k_2} \left\{ r > 0 : p_j(r, \nu) < 0 \right\}.
$$

For every $r \in \mathcal{I}(\nu)$ there exists a unique $\tilde{x} \in B_{\bar{x}}(r)$ such that $F(\tilde{x}) = 0$. If moreover each radii polynomial has the form $p_j(r, \nu) = a^{(j)}_n r^n + \dots + a^{(j)}_1 r - r + a^{(j)}_0$ with all $a^{(j)}_i \ge 0$ (the form the bounds take when $F$ has polynomial nonlinearities of degree at most $n$; Remark 1 and the proof of Proposition 2 (not read; unverified)) and $\mathcal{I}(\nu) \ne \emptyset$, then $\mathcal{I}(\nu)$ is an open interval.

## Depends on

- [Newton-like fixed-point operator and radii polynomials](newton-like-operator-and-radii-polynomial.md)

## Proof depends on

- [Newton-like fixed-point operator and radii polynomials](newton-like-operator-and-radii-polynomial.md)
- [Local convergence of fixed-point iteration](../../numerical-analysis/nonlinear-equations-and-optimisation-methods/fixed-point-iteration/local-convergence-of-fixed-point-iteration.md)

## Sources

- A. Hungria, J.-P. Lessard, and J. D. Mireles James, *Rigorous numerics for analytic solutions of differential equations: the radii polynomial approach*, Math. Comp. 85(299) (2016), 1427–1459, Section 3, Propositions 1 and 2, [DOI:10.1090/mcom/3046](https://doi.org/10.1090/mcom/3046).
- J. B. van den Berg and R. Sheombarsing, *Rigorous numerics for ODEs using Chebyshev series and domain decomposition*, J. Comput. Dyn. 8(3) (2021), 353–401, Section 3.3, Theorem 1 and Corollary 1, [DOI:10.3934/jcd.2021015](https://doi.org/10.3934/jcd.2021015).
