# Unique continuation for many-body Schrödinger operators

Let $d,N\ge1$ be integers, and let $v,w$ be real potentials on $\mathbb R^d$, with $w$ even. Let $H^N(v)$ be the many-body Schrödinger expression with interaction $w$. For $N=1$, its pair-interaction sum is empty.

Write $B_R=\{x\in\mathbb R^d:|x|<R\}$ and let $\mathbf 1_{B_R}$ denote its indicator function. For every $\delta>0$ there is a constant $\varepsilon_{\delta,d,N}>0$, depending only on $\delta,d,N$, such that the following holds. Assume that for every $R>0$ there is a constant $c_R$ such that

$$
|v|^2\mathbf 1_{B_R}+|w|^2\mathbf 1_{B_R}
\le\varepsilon_{\delta,d,N}(-\Delta)^{3/2-2\delta}+c_R
\qquad\text{in }\mathbb R^d.
$$

This is an inequality of quadratic forms. Here $-\Delta$ is the positive Laplacian on $\mathbb R^d$; its power is a fractional power, and the last term is scalar multiplication.

Let $\Psi\in H^2_{\mathrm{loc}}(\mathbb R^{dN})$ solve

$$
H^N(v)\Psi=0.
$$

If $\Psi$ vanishes on a set of positive Lebesgue measure, or vanishes to infinite order at a point of $\mathbb R^{dN}$, then $\Psi=0$ almost everywhere.

## Context

Graduate/research.

## Depends on

- [Many-body Schrödinger Hamiltonian](many-body-schrodinger-hamiltonian.md)
- [Vanishing to infinite order](vanishing-to-infinite-order.md)

## Proof depends on

- [Strong unique continuation](strong-unique-continuation.md)
- Garrigue, §3, lifting the one-body potential bounds to the many-body coordinates and bounding the total potential.

## Expansion

Represent the potential-bound steps of §3 as prerequisite pages. The strong unique continuation prerequisite remains open because its imported Carleman estimate and proof dependencies require representation. Resolve the radius quantification in the vanishing definition.

For application to the Hohenberg–Kohn theorem, represent the implication from its $L^p+L^\infty$ hypotheses to the required potential bound. The displayed integrability example in the revised arXiv Corollary 1.2 uses $p>\max(2d/3)$; it is separate from the potential-bound hypothesis above. The Hohenberg–Kohn page retains the stronger condition $p>\max(2d/3,2)$.

## Sources

- Louis Garrigue, *Unique continuation for many-body Schrödinger operators and the Hohenberg-Kohn theorem*, Math. Phys. Anal. Geom. 21 (2018), article 27, §1.2, Corollary 1.2, and §3, its proof. Author's revised version: [arXiv:1804.07564v7](https://arxiv.org/abs/1804.07564v7), the same section and corollary locators.
