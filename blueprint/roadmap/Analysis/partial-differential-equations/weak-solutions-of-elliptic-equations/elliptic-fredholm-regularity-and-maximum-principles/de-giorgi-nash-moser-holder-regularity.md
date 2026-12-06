# De Giorgi–Nash–Moser interior Hölder regularity

Every weak solution of a uniformly elliptic divergence-form equation with merely bounded measurable coefficients is locally Hölder continuous in the interior, with exponent and constant depending only on dimension and ellipticity.

Let $U \subseteq \mathbb{R}^n$ be open and let $A = (a^{ij}) \in L^\infty(U; \mathbb{R}^{n \times n})$ satisfy $\lambda |\xi|^2 \le \sum_{i,j} a^{ij}(x)\xi_i\xi_j$ and $|a^{ij}(x)| \le \Lambda$ almost everywhere on $U$ for constants $0 < \lambda \le \Lambda$. If $u \in H^1(U)$ is a weak solution of $-\operatorname{div}(A \nabla u) = 0$ in $U$, then there exist an exponent $\alpha \in (0, 1)$ and a constant $C > 0$, depending only on $n$ and $\Lambda / \lambda$, such that after modification on a set of measure zero, $u \in C^{0,\alpha}_{\mathrm{loc}}(U)$ and for every ball $B_R(x_0) \subset\subset U$,

$$
\operatorname*{osc}_{B_r(x_0)} u \le C \Bigl(\frac{r}{R}\Bigr)^\alpha \operatorname*{osc}_{B_R(x_0)} u \qquad (0 < r \le R),
$$

with $[u]_{C^{0,\alpha}(B_{R/2}(x_0))} \le C R^{-\alpha - n/2} \|u\|_{L^2(B_R(x_0))}$.

## Remarks

This linear estimate is a step in the solution of Hilbert's nineteenth problem, not an analyticity theorem by itself. For a minimizer of a variational problem with a smooth, uniformly convex integrand, the derivatives solve the differentiated Euler–Lagrange equation, a linear equation of this form; the estimate makes them Hölder continuous, and Schauder estimates, under further regularity hypotheses on the integrand, give higher regularity and analyticity.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1(U)$](../mem-h1-on.md)
- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-holder.md)

## Proof depends on

- [Caccioppoli energy inequality for divergence-form elliptic equations](caccioppoli-inequality-for-divergence-elliptic.md)
- [Harnack inequality for second-order uniformly elliptic equations](harnack-inequality-for-uniformly-elliptic-operators.md)
- [Sobolev–Gagliardo–Nirenberg embedding on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-embedding-on-domains.md)
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md)

## Expansion

A complete decomposition either follows Moser's route (Caccioppoli estimate -> Moser $L^2$-to-$L^\infty$ iteration -> weak Harnack inequality via John–Nirenberg BMO -> Moser Harnack inequality -> geometric oscillation decay $\operatorname{osc}_{B_{R/2}} u \le (1 - \delta) \operatorname{osc}_{B_R} u$) or De Giorgi's route (truncated Caccioppoli energy inequalities for $(u - k)^+$ -> De Giorgi isoperimetric / Sobolev iteration lemma -> oscillation decrease on concentric balls).

## Sources

- E. De Giorgi, Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli regolari, *Mem. Accad. Sci. Torino Cl. Sci. Fis. Mat. Nat.* (3) 3 (1957), 25–43.
- [J. Nash, Continuity of solutions of parabolic and elliptic equations, *Amer. J. Math.* 80 (1958), 931–954](https://doi.org/10.2307/2372841).
- [J. Moser, On Harnack's theorem for elliptic differential equations, *Comm. Pure Appl. Math.* 14 (1961), 577–591](https://doi.org/10.1002/cpa.3160140329).
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 8.9, Theorem 8.22, pp. 200–201.
