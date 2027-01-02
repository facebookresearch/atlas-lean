# First-order inner equations and the Mullins–Sekerka interface laws

Let $F(s) = \frac14 (s^2 - 1)^2$, let $q(z) = \tanh(z / \sqrt 2)$ be the [interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), and let $c_0 = \frac{2 \sqrt 2}{3}$.

1. For real numbers $\mu$ and $\kappa$ the equation

    $$
    - w'' + F''(q)\, w = \mu - \kappa\, q'
    $$

    has a bounded solution $w \in C^2(\mathbb R)$ if and only if $\mu = \dfrac{c_0}{2} \kappa$.
2. For real numbers $V$, $a_+$ and $a_-$ the equation $m'' = V q'$ has a solution $m \in C^2(\mathbb R)$ with $m'(z) \to a_\pm$ as $z \to \pm \infty$ if and only if $V = \frac12 (a_+ - a_-)$.

These are the first two inner equations of the rescaled Cahn–Hilliard system $u_t = \Delta \mu$, $\mu = - \varepsilon \Delta u + \varepsilon^{-1} F'(u)$ at a smooth evolving hypersurface $\Gamma_t = \partial \Omega_t^+$. Let $d(\cdot, t)$ be the signed distance to $\Gamma_t$, positive in $\Omega_t^+$, let $\nu$ be the unit normal pointing out of $\Omega_t^+$, let $\kappa$ be the sum of the principal curvatures, positive if $\Omega_t^+$ is convex, and let $V$ be the normal velocity in the direction $\nu$. Near $\Gamma_t$ insert $u = q(d / \varepsilon) + \varepsilon w(d / \varepsilon)$ and $\mu = \mu^0 + \varepsilon m(d / \varepsilon)$, where $\mu^0$ is a function on $\Gamma_t$, extended constantly along the normals. On $\Gamma_t$ the terms of order $1$ in the second equation of the system are those in item 1 with $\mu = \mu^0$, and the terms of order $\varepsilon^{-1}$ in the first one are those in item 2. Matching with a potential $\mu^0$ outside means that $a_+$ and $a_-$ are the derivatives of $\mu^0$ in the direction $- \nu$ on the inner and on the outer side. So the two conditions become

$$
\mu^0 = \frac{c_0}{2} \kappa, \qquad V = \frac12 \bigl[ \partial_\nu \mu^0 \bigr]_{\Gamma_t} \qquad \text{on } \Gamma_t ,
$$

with the jump taken as outer minus inner value. This formal computation gives the interface laws, but it proves no convergence.

## Depends on

- [Interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), for $q$
- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md), for the quartic potential

## Proof depends on

- [Derivative of the interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-interface-profile.md)
- [The interface profile solves the heteroclinic equation](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-deriv-interface-profile.md)
- [The interface profile tends to the tumour phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-top.md)
- [The interface profile tends to the host phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-bot.md)
- [Value of the surface tension](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/surface-tension-eq.md), for the integral of $(q')^2$
- [Linearization of the double-well equation at the optimal profile](linearization-at-the-optimal-profile.md)

## Expansion

A good expansion treats the two equations separately, and gives the terms of the expansion of $\Delta$ in the signed distance a page of their own.

## Sources

- ATLAS, [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md), for the definitions only. The main result is derived here.
