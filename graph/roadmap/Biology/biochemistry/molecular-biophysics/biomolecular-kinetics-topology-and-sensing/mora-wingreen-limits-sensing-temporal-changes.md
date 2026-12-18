# Mora-Wingreen theorem: fundamental limit on the precision of sensing a temporal concentration ramp by a single cell

A cell that measures a linearly changing ligand concentration with a perfectly absorbing surface over a time window can estimate the rate of change only with an error set by the arrival statistics of ligand molecules.

Let ligand concentration near a cell change linearly, $c(t)=c_0+rt$ for $t\in[-T/2,T/2]$, with $c_0>0$ and $|r|T<2c_0$, and let a perfectly absorbing sphere of radius $a>0$ in a medium with diffusion constant $D>0$ register molecule arrivals as a Poisson process of intensity $4\pi Dac(t)$. Let $\hat r$ be an unbiased estimator of $r$ from the arrival times.

**Theorem (Mora and Wingreen, 2010).** Under the hypotheses above, for small relative change $|r|T\ll c_0$, the Cramer-Rao bound gives:

$$
\mathrm{Var}(\hat r)\ \ge\ \frac{3\,c_0}{\pi\,D\,a\,T^{3}}\,\bigl(1+o(1)\bigr),
$$

and the maximum-likelihood estimator attains this bound asymptotically; the $T^{-3}$ scaling contrasts with the $T^{-1}$ scaling of static concentration sensing. The source also treats receptors that bind and unbind, where binding durations modify the constant.

## Depends on

None.

## Proof depends on

- [Cramér–Rao inequality](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ligand arrivals at an absorbing sphere as an inhomogeneous Poisson process.
2. Likelihood of arrival times and sufficient statistics for a linear intensity.
3. Fisher information for the ramp rate and the Cramer-Rao bound.
4. Scaling law and comparison with static sensing.

## Sources

- [T. Mora and N. S. Wingreen, *Limits of sensing temporal concentration changes by single cells*, Physical Review Letters 104 (2010), 248101.](https://doi.org/10.1103/PhysRevLett.104.248101)
