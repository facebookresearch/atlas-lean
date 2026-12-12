# Ducrot–Magal traveling waves for infection-age structured epidemics with diffusion

For an infection-age structured epidemic in which infected individuals diffuse in space, travelling waves exist for every speed above an explicit minimal speed determined by the infection-age kernel, and none exist for smaller speeds.

Let susceptibles $S(t,x)$ and infecteds $i(t,a,x)$ of infection age $a$ satisfy $\partial_tS=-S\int_0^\infty\beta(a)i\,da$, $(\partial_t+\partial_a)i=d\,\partial_{xx}i-\nu(a)i$, $i(t,0,x)=S\int_0^\infty\beta(a)i(t,a,x)\,da$, with $d>0$, bounded nonnegative $\beta$, $\nu\ge 0$, survival $\pi(a)=e^{-\int_0^a\nu}$, initial susceptible density $S_0>0$ and $R_0=S_0\int_0^\infty\beta\pi\,da>1$.

**Theorem (Ducrot and Magal, 2009).** Under the hypotheses above, travelling waves connecting the disease-free state to a state with fewer susceptibles exist for every $c>c^*$ and for no $c<c^*$, where

$$
c^*=\inf\Bigl\{c>0:\ \exists\,\lambda>0\ \ S_0\int_0^\infty\beta(a)\,\pi(a)\,e^{(d\lambda^2-c\lambda)a}\,da=1\Bigr\}.
$$

The proof uses the theory of integrated semigroups for the age-structured transport problem and a sub- and supersolution construction combined with a fixed-point argument.

## Depends on

None.

## Proof depends on

- [Schauder Fixed Point](../../../../Analysis/not-yet-classified/schauder-fixed-point.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Infection-age structured model with diffusion and its travelling-wave reformulation.
2. Characteristic equation obtained along characteristics and the minimal speed $c^*$.
3. Integrated semigroup framework, fixed-point construction for $c>c^*$ and nonexistence for $c<c^*$.

## Sources

- [A. Ducrot and P. Magal, *Travelling wave solutions for an infection-age structured model with diffusion*, Proceedings of the Royal Society of Edinburgh A 139 (2009), 459-482](https://doi.org/10.1017/S0308210507000455)
