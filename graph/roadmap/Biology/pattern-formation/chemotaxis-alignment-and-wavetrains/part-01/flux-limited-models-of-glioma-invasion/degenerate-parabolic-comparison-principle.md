# Degenerate parabolic comparison principle

This page is about a scalar parabolic equation whose diffusion and transport terms carry the factor $(u - M)$, so they degenerate at the level $u$, as in volume-filling models of cell invasion. It asks whether a solution that starts at or below $u$ can cross that level.

**Setting.** Let $\Omega \subset \mathbb{R}^n$ be a bounded domain with smooth boundary $\partial\Omega$ and outer unit normal $\nu$, and let $T > 0$. The coefficients are functions $a : (0,T)\times\Omega\times\mathbb{R}\times\mathbb{R}^n \to \mathbb{R}^{n\times n}$, $b : (0,T)\times\Omega\times\mathbb{R}\times\mathbb{R}^n \to \mathbb{R}^n$ and $c : (0,T)\times\Omega\times\mathbb{R} \to \mathbb{R}$. The condition $\xi^\top a\,\xi \ge 0$ holds for all $\xi \in \mathbb{R}^n$ and all arguments of $a$. Lipschitz in $M$ near $u$ means Lipschitz in the third argument on $[u - \epsilon, u + \epsilon]$ for some $\epsilon > 0$. $C^{1,2}$ means continuously differentiable once in $t$ and twice in $x$. $M_0 = M(0,\cdot)$ is the initial datum.

**Lemma (degenerate comparison principle).** Let $u \in \mathbb{R}$ and let $M \in C^{1,2}((0,T)\times\Omega)$ solve

$$
M_t = \nabla\cdot\big(a(t,x,M,\nabla M)(u - M)\nabla M\big) + \nabla\cdot\big(b(t,x,M,\nabla M)(u - M)\big) + c(t,x,M)
$$

with zero flux $\big(a(u - M)\nabla M + b(u - M)\big)\cdot\nu = 0$ on $\partial\Omega$ and $M(0, \cdot) \le u$, where $a$ (matrix-valued) and $b$ are $C^1$, $\xi^\top a\,\xi \ge 0$, $c$ is continuous, Lipschitz in $M$ near $u$ and $c(t,x,u) = 0$. Then $M \le u$ on $(0,T)\times\Omega$.

## Expansion

The degenerate factor $(u - M)$ makes the diffusion and transport coefficients vanish at the level $u$, so the ordinary parabolic maximum principle does not apply directly. The comparison lemma handles this: the degenerate factor $(u - M)$ kills the transport terms at the level $u$, and the Lipschitz reaction with $c(\cdot,\cdot,u) = 0$ prevents crossing, via a Gronwall argument on the positive part $(M - u)_+$.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- Anne Dietrich, Niklas Kolbe, Nikolaos Sfakianakis and Christina Surulescu, "Multiscale modeling of glioma invasion: from receptor binding to flux-limited macroscopic PDEs", arXiv (2020), Lemma 1.2 (subsection "Invariant sets of regular solution components"), <https://doi.org/10.48550/arXiv.2010.03277>.
