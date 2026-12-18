# Bacaër–Abdurahman resonance of the epidemic threshold in a periodic environment

For a periodically forced epidemic with a single infected compartment, the periodic basic reproduction number equals the time average of the instantaneous one for every forcing period, whereas with an additional latent stage it depends on the period and tends to the reproduction number of the time-averaged system as the period tends to zero.

Let $\beta$ be continuous, positive and $1$-periodic, let $T>0$, and consider the linearized infected subsystems at a disease-free state with susceptible density $S_0>0$: the SIR case $I'=\beta(t/T)S_0I-\gamma I$, and the SEIR case $E'=\beta(t/T)S_0I-\kappa E$, $I'=\kappa E-\gamma I$, with constants $\kappa,\gamma>0$. Let $R_0(T)$ be the spectral radius of the associated next-generation operator on continuous $T$-periodic functions, and $\bar R=S_0\int_0^1\beta(s)\,ds/\gamma$.

**Theorem (Bacaër and Abdurahman, 2008).** Under the hypotheses above, in the SIR case

$$
R_0(T)=\bar R\qquad\text{for every }T>0,
$$

while in the SEIR case $R_0(T)$ in general depends on $T$ and $R_0(T)\to\bar R$ as $T\to 0$; for sinusoidal forcing $\beta(s)=\beta_0(1+\varepsilon\cos 2\pi s)$ the source computes $R_0(T)$ as the largest eigenvalue of an explicit infinite tridiagonal matrix, showing that its dependence on the period is not monotone in general.

## Depends on

None.

## Proof depends on

- [Threshold dynamics of compartmental epidemic models in periodic environments](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/threshold-dynamics-in-periodic-environments.md)
- [Floquet's theorem](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/floquet-s-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Periodic next-generation operator for the linearized SIR and SEIR systems.
2. Scalar case: the Floquet exponent $\int_0^T(\beta(t/T)S_0-\gamma)\,dt/T$ and the identity $R_0(T)=\bar R$.
3. Fast-forcing limit for the SEIR case and the tridiagonal eigenvalue problem for sinusoidal forcing.

## Sources

- [N. Bacaër and X. Abdurahman, *Resonance of the epidemic threshold in a periodic environment*, Journal of Mathematical Biology 57 (2008), 649-673](https://doi.org/10.1007/s00285-008-0183-1)
