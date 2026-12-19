# Hadeler–van den Driessche backward bifurcation in epidemic control

When control or behavioural effort depends on prevalence, the endemic branch can leave the disease-free state backward at $R_0=1$; if the branch also turns, there are two endemic equilibria for some $R_0<1$, so reducing $R_0$ below one need not eradicate the disease.

Let an SIRS-type model with prevalence-dependent control have basic reproduction number $R_0>0$, and suppose its endemic equilibria are the positive solutions $I^*>0$ of a scalar equation $R_0=\Phi(I^*)$, where $\Phi$ is continuously differentiable on $[0,\bar I)$ with $\Phi(0)=1$, determined by the model's control terms; the disease-free equilibrium is locally stable for $R_0<1$ and unstable for $R_0>1$.

**Theorem (Hadeler and van den Driessche, 1997).** Under the hypotheses above, the endemic branch $\{(R_0,I):R_0=\Phi(I)\}$ bifurcates from the disease-free equilibrium at $R_0=1$; locally it lies in $R_0>1$ if $\Phi'(0)>0$ (forward bifurcation) and in $R_0<1$ if

$$
\Phi'(0)<0 ,
$$

(backward bifurcation). If $\Phi'(0)<0$ and $\Phi(I)>1$ for some $I\in(0,\bar I)$, then $\Phi$ attains a minimum $R_c<1$ at an interior point and for every $R_0\in(R_c,1)$ there are at least two endemic equilibria; for the control models of the source, $\Phi$ and $\Phi'(0)$ are computed explicitly and the larger endemic equilibrium is stable while the smaller is a saddle.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Model with prevalence-dependent control and the scalar equilibrium equation $R_0=\Phi(I)$.
2. Direction of bifurcation from the sign of $\Phi'(0)$ and the turning point $R_c$.
3. Stability of the two endemic branches and hysteresis.

## Sources

- [K. P. Hadeler and P. van den Driessche, *Backward bifurcation in epidemic control*, Mathematical Biosciences 146 (1997), 15-35](https://doi.org/10.1016/S0025-5564(97)00027-8)
