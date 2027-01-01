# Complex profile in the enzyme inlet layer

In the tube model without diffusion put $Y=y/\varepsilon$. At fixed $t>0$ freeze the substrate at $F=f(t)\ge 0$. Use the scaled constants $K_s>0$, $L_s$ and $\mu=K_s-L_s$ of the tube model.

**Corollary of the frozen-substrate fast transient.** Let $C(Y)$ be the fast transient evaluated at $Y$ with the following arguments in the dimensionless inlet equation:

$$
(k_1,k_b,k_2,e_0,\bar s,c_0)=(1,L_s,\mu,1,F,0).
$$

These are the arguments of the transient, not the dimensional rate constants of the tube. For $Y\ge 0$ the resulting complex fraction is

$$
C(Y)=\frac{F}{K_s+F}\left(1-\exp\bigl(-(K_s+F)Y\bigr)\right)
$$

and satisfies the formal leading inlet equation and inlet value

$$
\frac{dC}{dY}=F(1-C)-K_s C,\qquad C(0)=0.
$$

## Depends on

- [Enzyme transport in a tube without diffusion](enzyme-transport-in-a-tube-without-diffusion.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Fast transient of the complex with frozen substrate](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/fast-transient.md)

## Proof depends on

- [Michaelis constant](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md): the scaled value is $L_s+\mu=K_s$.
- [Quasi-steady-state value of the complex](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/qss-complex.md): use the frozen substrate $F$ and unit enzyme scale.
- [Fast transient solves the boundary-layer equation](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/has-deriv-at-fast-transient.md): the denominator $K_s+F$ is positive.
- [Mass-action rate of the enzyme–substrate complex](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/complex-rate.md): the free enzyme fraction is $1-C(Y)$.

## Sources

- A. C. Fowler, [*Convective Diffusion of an Enzyme Reaction*](https://people.maths.ox.ac.uk/fowler/papers/1977.1.pdf#page=5), *SIAM Journal on Applied Mathematics* 33 (1977), no. 2, 289–297, §3, p. 293, (28)–(31) and the leading-order substitution before (30).
- ATLAS, `library/Domains/Biology/Dynamics/MichaelisMenten.lean`, `fastTransient` and `hasDerivAt_fastTransient`, lines 199–209, with `michaelisConstant`, `complexRate` and `qssComplex`, lines 69–70, 77–78 and 112–113, for the frozen-substrate formula and derivative.
