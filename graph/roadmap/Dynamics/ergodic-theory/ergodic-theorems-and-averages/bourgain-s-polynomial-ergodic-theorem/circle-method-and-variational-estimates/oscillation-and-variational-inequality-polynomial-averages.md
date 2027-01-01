# Jump and $r$-variational inequalities for polynomial ergodic averages

Polynomial ergodic averages on any invertible measure-preserving system satisfy uniform $L^p$ jump and $r$-variational bounds ($r > 2$, $1 < p < \infty$), directly implying almost-everywhere convergence along integer polynomials.

Let $(X, \mathcal{B}, \mu)$ be a $\sigma$-finite measure space, let $T : X \to X$ be an invertible measure-preserving transformation, and let $P \in \mathbb{Z}[x]$ be a nonconstant integer polynomial with positive leading coefficient. Write $A_N^P f(x) = \frac{1}{N} \sum_{k=0}^{N-1} f(T^{P(k)} x)$ for $N \ge 1$.

1. **Uniform jump inequality ($1 < p < \infty$, Mirek–Stein–Zorin-Kranich):** For every $1 < p < \infty$, there exists a constant $C_{P, p} > 0$ depending only on $P$ and $p$ such that for every $f \in L^p(X, \mu)$,

$$\sup_{\lambda > 0} \lambda \left\| N_\lambda(A_N^P f : N \ge 1)^{1/2} \right\|_{L^p(X, \mu)} \le C_{P, p} \|f\|_{L^p(X, \mu)}.$$

2. **$r$-variational inequality ($1 < p < \infty$, $r > 2$, Mirek–Stein–Trojan):** For every $1 < p < \infty$ and every real $r > 2$, there exists a constant $C_{P, p, r} > 0$ such that for every $f \in L^p(X, \mu)$,

$$\left\| V^r(A_N^P f : N \ge 1) \right\|_{L^p(X, \mu)} \le C_{P, p, r} \|f\|_{L^p(X, \mu)}.$$

Because finiteness of $N_\lambda(A_N^P f(x))$ for every $\lambda > 0$ (or of $V^r(A_N^P f(x))$ for some $r > 2$) forces $(A_N^P f(x))_{N \ge 1}$ to be Cauchy, either bound implies almost-everywhere convergence of $A_N^P f$ for all $f \in L^p(X, \mu)$ ($1 < p < \infty$) without requiring a dense convergence subspace.

## Depends on

- [$r$-variation seminorm and $\lambda$-jump counting function](r-variation-and-lambda-jump-seminorms.md)
- [Polynomial ergodic averages](../polynomial-ergodic-average.md)

## Proof depends on

- [Calderón transference principle for ergodic maximal and variational bounds](calderon-transference-principle.md)
- [Weyl differencing and minor-arc decay for polynomial multipliers](weyl-differencing-minor-arc-bound.md)
- [Hardy–Littlewood major-arc approximation for polynomial multipliers](hardy-littlewood-major-arc-approximation.md)
- [Bourgain's multi-frequency maximal inequality](bourgain-multi-frequency-maximal-inequality.md)
- [$r$-variation seminorm and $\lambda$-jump counting function](r-variation-and-lambda-jump-seminorms.md)
- [Polynomial ergodic averages](../polynomial-ergodic-average.md)

## Expansion

Decompose the proof into: (1) splitting $V^r(A_N^P f)$ into long variations over dyadic scales $N = 2^k$ and short variations within each dyadic block $[2^k, 2^{k+1}]$, (2) Lépingle's martingale $r$-variational inequality ($r > 2$) applied to a martingale approximation on each major arc, with a separate comparison estimate, (3) multi-frequency variational and jump estimates (combining Bourgain's entropy method with Rademacher–Menshov orthogonal summation), and (4) Calderón transference from $\ell^p(\mathbb{Z})$ to $(X, \mu, T)$.

## Remarks

This quantitative estimate supplies the harmonic-analytic engine behind [Bourgain's polynomial ergodic theorem](../bourgain-polynomial-ergodic.md).

## Sources

- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989), 5–41, §7, [DOI: 10.1007/bf02698838](https://doi.org/10.1007/bf02698838).
- M. Mirek, E. M. Stein, and B. Trojan, *$\ell^p(\mathbb{Z}^d)$-estimates for discrete operators of Radon type: Variational estimates*, Invent. Math. 209(3) (2017), 665–748, Theorem 1.1, [DOI: 10.1007/s00222-017-0718-4](https://doi.org/10.1007/s00222-017-0718-4).
- M. Mirek, E. M. Stein, and P. Zorin-Kranich, *Jump inequalities for translation-invariant operators of Radon type on $\mathbb{Z}^d$*, Adv. Math. 365 (2020), 107065, Theorem 1.1, [DOI: 10.1016/j.aim.2020.107065](https://doi.org/10.1016/j.aim.2020.107065).
