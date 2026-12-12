# Salmani–van den Driessche disease transmission in a patchy environment

In a multipatch SEIRS model with migration of all classes and disease-induced death, the disease-free equilibrium is globally asymptotically stable when the reproduction number is below one, and the disease is uniformly persistent when it exceeds one under irreducible migration.

Let $n\ge 2$ patches carry SEIRS dynamics with standard or mass-action incidence, recruitment and death at positive rates, disease-induced death rates $\ge 0$, and migration of susceptible, exposed, infectious and recovered individuals given by matrices whose off-diagonal entries are nonnegative; assume the migration matrix of infectious individuals is irreducible. Let $R_0=\rho(FV^{-1})$ be the next-generation reproduction number at the disease-free equilibrium.

**Theorem (Salmani and van den Driessche, 2006).** Under the hypotheses above, the disease-free equilibrium is globally asymptotically stable if $R_0<1$, and if $R_0>1$ the disease is uniformly persistent: there is $\varepsilon>0$ such that

$$
\liminf_{t\to\infty}\sum_{i=1}^{n}\bigl(E_i(t)+I_i(t)\bigr)\ge\varepsilon
$$

for every solution with $\sum_i(E_i(0)+I_i(0))>0$; when infectious individuals do not travel, the disease can die out in some patches and persist in others.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multipatch SEIRS model with migration and its disease-free equilibrium.
2. Next-generation reproduction number and global stability of the disease-free equilibrium by comparison.
3. Uniform persistence via acyclicity of the boundary flow and the effect of restricted travel.

## Sources

- [M. Salmani and P. van den Driessche, *A model for disease transmission in a patchy environment*, Discrete and Continuous Dynamical Systems B 6 (2006), 185-202](https://doi.org/10.3934/dcdsb.2006.6.185)
