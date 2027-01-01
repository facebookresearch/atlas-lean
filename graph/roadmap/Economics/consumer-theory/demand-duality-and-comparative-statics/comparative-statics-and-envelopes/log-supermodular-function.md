# Log-supermodular functions and TP2 kernels

A nonnegative function on a lattice is log-supermodular when the product of its values at the join and meet dominates the product at the original points. On a product of two chains this is total positivity of order two, the key complementarity notion for monotone comparative statics under uncertainty.

**Setting.** Let $X\subseteq\mathbb{R}^n$ be a sublattice for the componentwise order, so $x\vee y=\max(x,y)$ and $x\wedge y=\min(x,y)$ (componentwise) lie in $X$ for $x,y\in X$.

**Log-supermodular functions.** The notion is that of [the page on log-supermodular densities](../../../general-equilibrium/structure-of-equilibrium-and-comparative-statics/comparative-statics-under-uncertainty/log-supermodular-densities-characterize-comparative-statics.md), stated there for products of subsets of the line and used here on the sublattice $X$: a function $f:X\to\mathbb{R}_+$ is log-supermodular if

$$
f(x\vee y)\,f(x\wedge y)\ge f(x)\,f(y)\qquad\text{for all }x,y\in X.
$$

If $f>0$ this holds if and only if $\ln f$ is supermodular, i.e. $\ln f(x\vee y)+\ln f(x\wedge y)\ge \ln f(x)+\ln f(y)$.

**Definition (TP2 kernel).** Let $S,T\subseteq\mathbb{R}$. A kernel $K:S\times T\to\mathbb{R}_+$ is totally positive of order two if

$$
K(s',t')\,K(s'',t'')\ge K(s',t'')\,K(s'',t')\qquad\text{for all }s'<s'',\ t'<t'',
$$

which is log-supermodularity of $K$ on the lattice $S\times T$.

**Facts.** Products of log-supermodular functions are log-supermodular. If $X$ is an open box and $f>0$ is twice continuously differentiable, $f$ is log-supermodular if and only if $\partial^2\ln f/\partial x_i\partial x_j\ge 0$ for all $i\ne j$.

## Depends on

- [Log-supermodular densities characterize comparative statics under uncertainty](../../../general-equilibrium/structure-of-equilibrium-and-comparative-statics/comparative-statics-under-uncertainty/log-supermodular-densities-characterize-comparative-statics.md), for the notion of a log-supermodular function

## Proof depends on

None.

## Sources

- [Quah and Strulovici (2012), Aggregating the Single Crossing Property, Econometrica 80, 2333–2348](https://doi.org/10.3982/ecta9869)
- [Milgrom and Segal (2002), Envelope Theorems for Arbitrary Choice Sets, Econometrica 70, 583–601 (related background)](https://doi.org/10.1111/1468-0262.00296)
