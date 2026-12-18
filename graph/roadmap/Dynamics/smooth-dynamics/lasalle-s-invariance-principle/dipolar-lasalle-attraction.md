# LaSalle attraction for the homogeneous dipolar equation

Let $n\ge 2$ be an integer, let $S=\mathbb S^{n-1}\subset\mathbb R^n$ carry its rotation-invariant probability measure $d\omega$, and fix $\sigma>0$. For an integrable function $g$ on $S$ write $J[g]=\int_S\omega g(\omega)\,d\omega$. Let $f\in C^\infty((0,\infty)\times S)$ be strictly positive and write $f(t)=f(t,\cdot)$. Suppose $\int_S f(t)\,d\omega=1$ for every $t>0$ and that $f$ solves

$$
\partial_t f=\nabla_\omega\cdot\bigl(f\nabla_\omega(\sigma\log f-\omega\cdot J[f(t)])\bigr),
$$

where $\nabla_\omega$ and $\nabla_\omega\cdot$ are the gradient and divergence for the round metric and the inner product with $\omega$ is Euclidean. Use Sobolev norms $\|h\|_{H^s(S)}=\|(I-\Delta_\omega)^{s/2}h\|_{L^2(d\omega)}$, where $I$ is the identity operator, $\Delta_\omega$ is the nonpositive Laplace–Beltrami operator for the round metric, and the power is defined spectrally. Assume that for each integer $m\ge 0$, both $f(t)$ and $\partial_t f(t,\cdot)$ are bounded in $H^m(S)$ uniformly for $t\ge 1$. Then the dipolar Onsager free energy has a finite limit $F_\infty=\lim_{t\to\infty}\mathcal F_\sigma(f(t))$. The set $E_\infty$ of smooth nonnegative densities $g$ with $\int_S g\,d\omega=1$, $\mathcal D_\sigma(g)=0$, and $\mathcal F_\sigma(g)=F_\infty$ is nonempty. For every real $s$,

$$
\lim_{t\to\infty}\inf_{g\in E_\infty}\|f(t)-g\|_{H^s(S)}=0.
$$

## Depends on

- [Dipolar Onsager free energy on the sphere](dipolar-onsager-free-energy.md)
- [Dipolar free-energy dissipation functional](dipolar-free-energy-dissipation-functional.md)

## Proof depends on

- [Free-energy dissipation for homogeneous dipolar alignment](dipolar-free-energy-dissipation.md)

## Sources

- A. Frouvelle and J.-G. Liu, "Dynamics in a kinetic model of oriented particles with phase transition", SIAM Journal on Mathematical Analysis (2012), doi:10.1137/110823912, arXiv:1101.2380v1, Section 3.2, Proposition 3.2, with the uniform bounds used in its proof taken as hypotheses.
