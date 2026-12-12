# Hethcote–van den Driessche epidemiological models with nonlinear incidence

For SEIRS models with incidence $\beta I^pS/N^p$, disease-induced deaths and varying population size, the dynamics reduce to proportions; for $p>1$ the disease-free state is always locally stable, and there are parameter values with two endemic equilibria and with Hopf bifurcation of an endemic equilibrium.

Let $N=S+E+I+R$ evolve with births at per-capita rate $b>0$ into $S$, natural death rate $d>0$, latent, infectious and immune exit rates $\epsilon,\gamma,\delta>0$, disease-induced death rate $\alpha\ge 0$ and incidence $\beta I^pS/N^p$ with $\beta>0$ and $p\ge 1$, which is homogeneous of degree one. The proportions $s,e,i,r$ then satisfy an autonomous system with incidence $\beta i^ps$, and $\dot N=(b-d-\alpha i)N$.

**Theorem (Hethcote and van den Driessche, 1991).** Under the hypotheses above, for $p=1$ the disease-free proportion equilibrium is locally asymptotically stable if $R_0<1$ and unstable if $R_0>1$, where

$$
R_0=\frac{\beta\,\epsilon}{(\epsilon+b)(\gamma+\alpha+b)},
$$

while for $p>1$ the disease-free equilibrium is locally asymptotically stable for all parameters, since the incidence has zero derivative at $i=0$, and there are parameter values with two endemic proportion equilibria and parameter values at which an endemic equilibrium undergoes a Hopf bifurcation, giving periodic solutions of the unforced model.

## Depends on

None.

## Proof depends on

- [Supercritical and subcritical planar Hopf bifurcation](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/supercritical-and-subcritical-hopf-bifurcation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. SEIRS model with degree-one homogeneous incidence and disease mortality; reduction to proportions.
2. Linearization at the disease-free state for $p=1$ and $p>1$.
3. Endemic equilibria and Hopf bifurcation for $p>1$.

## Sources

- [H. W. Hethcote and P. van den Driessche, *Some epidemiological models with nonlinear incidence*, Journal of Mathematical Biology 29 (1991), 271-287](https://doi.org/10.1007/BF00160539)
