# Magal–McCluskey–Webb Lyapunov functional for infection-age models

For the SI model with infection-age-dependent infectivity and removal, a Lyapunov functional with an infection-age weight, together with asymptotic smoothness of the semiflow, proves global asymptotic stability of the endemic equilibrium whenever $R_0>1$.

Let $\Lambda,\mu>0$, let $\beta\in L^\infty_+(0,\infty)$ be the infectivity at infection age $a$ and $\nu\in L^\infty_+$ the additional removal rate, with survival $\pi(a)=\exp(-\int_0^a(\mu+\nu(s))ds)$. Consider $\dot S=\Lambda-\mu S-S\int_0^\infty\beta(a)i(t,a)\,da$, $\partial_ti+\partial_ai=-(\mu+\nu(a))i$, $i(t,0)=S(t)\int_0^\infty\beta(a)i(t,a)\,da$, on $\mathbb{R}_+\times L^1_+$, and let $R_0=\frac{\Lambda}{\mu}\int_0^\infty\beta(a)\pi(a)\,da$.

**Theorem (Magal, McCluskey and Webb, 2010).** Under the hypotheses above, if $R_0>1$ the endemic equilibrium $(S^*,i^*)$ attracts every solution with $\int_0^\infty\beta(a)i(0,a)\,da>0$ and is stable, using the Lyapunov functional built from $g(x)=x-1-\ln x$ and

$$
\alpha(a)=\int_a^\infty\beta(s)\frac{\pi(s)}{\pi(a)}\,ds,\qquad V=S^*g\Bigl(\frac{S}{S^*}\Bigr)+\int_0^\infty\alpha(a)\,i^*(a)\,g\Bigl(\frac{i(t,a)}{i^*(a)}\Bigr)da ,
$$

while for $R_0\le 1$ the disease-free equilibrium $(\Lambda/\mu,0)$ is globally asymptotically stable.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Solution of the Kermack–McKendrick age-of-infection model](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution-2.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Infection-age model as a semiflow on $\mathbb{R}_+\times L^1_+$, asymptotic smoothness and compact attractor.
2. Equilibria, $R_0$ and the infection-age weight $\alpha(a)$.
3. Derivative of the Lyapunov functional and the invariance principle on the attractor.

## Sources

- [P. Magal, C. C. McCluskey and G. F. Webb, *Lyapunov functional and global asymptotic stability for an infection-age model*, Applicable Analysis 89 (2010), 1109-1140](https://doi.org/10.1080/00036810903208122)
