# Roberts–Heesterbeek model-consistent estimation of R0 from incidence

For an emerging infection the observed exponential growth rate $r$ determines $R_0$ only through the model: $R_0=1+r/\gamma$ for SIR and $R_0=(1+r/\sigma)(1+r/\gamma)$ for SEIR with exponential stages, so the same growth rate corresponds to different $R_0$ under different structures.

Consider the infected subsystems linearized at a disease-free state with susceptible density $S_0>0$: the SIR case $I'=(\beta S_0-\gamma)I$ and the SEIR case $E'=\beta S_0I-\sigma E$, $I'=\sigma E-\gamma I$, with $\beta,\sigma,\gamma>0$, where $\sigma$ and $\gamma$ are total exit rates from the latent and infectious classes. Then $R_0=\beta S_0/\gamma$, and $r$ denotes the largest real eigenvalue of the linearized infected system.

**Theorem (Roberts and Heesterbeek, 2007).** Under the hypotheses above, $R_0=1+r/\gamma$ in the SIR case, and in the SEIR case $r>-\min(\sigma,\gamma)$ is the largest root of $(r+\sigma)(r+\gamma)=\sigma\beta S_0$, so that

$$
R_0=\Bigl(1+\frac{r}{\sigma}\Bigr)\Bigl(1+\frac{r}{\gamma}\Bigr).
$$

In both models $R_0>1$ if and only if $r>0$, and for a fixed observed $r>0$ the SEIR value exceeds the SIR value; the source derives analogous model-consistent relations for its multi-stage models from their characteristic equations.

## Depends on

None.

## Proof depends on

- [Euler–Lotka equation for the reproductive number](../../reproduction-numbers/euler-lotka-equation-and-the-reproduction-number/renewal-exp-iff-reproduction-number.md)
- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linearized SIR and SEIR infected subsystems and their dominant eigenvalues.
2. Characteristic equation $(r+\sigma)(r+\gamma)=\sigma\beta S_0$ and the relation to $R_0=\beta S_0/\gamma$.
3. Comparison of the SIR and SEIR relations at fixed growth rate.

## Sources

- [M. G. Roberts and J. A. P. Heesterbeek, *Model-consistent estimation of the basic reproduction number from the incidence of an emerging infection*, Journal of Mathematical Biology 55 (2007), 803-816](https://doi.org/10.1007/s00285-007-0112-8)
