# Filter recovery by the spike-triggered average under spherical symmetry

On a probability space let $S\in\mathbb R^d$, $d\ge 1$, have a spherically
symmetric law about zero, invariant under every orthogonal transformation,
with $E\|S\|<\infty$. Let $Y\in\{0,1\}$ indicate a spike. For a nonzero filter
$w\in\mathbb R^d$ and a Borel function $N:\mathbb R\to[0,1]$, assume

$$
T=w\cdot S,\qquad E[Y\mid\sigma(S)]=N(T)\quad\text{almost surely},\qquad p=E[N(T)]>0.
$$

Chichilnisky (2001) states the following filter-recovery result. The moments
$E[\|S\|N(T)]$ and $E[|T|N(T)]$ are finite. The population spike-triggered
average $M$ and its gain $\kappa$ satisfy

$$
M=E[S\mid Y=1]=\frac{E[S N(T)]}{p}=\kappa w,\qquad
\kappa=\frac{E[T N(T)]}{\|w\|^2 p}.
$$

If $\kappa\ne 0$, the line spanned by $M$ is exactly $\mathbb R w$: the
average recovers the filter up to a nonzero scalar. If $\kappa=0$, the
average is zero and gives no direction. In particular, $\kappa=0$ whenever
$N$ is even, meaning $N(-t)=N(t)$ for every real $t$.

## Depends on

- [The stimulus law given a spike in a linear–nonlinear model](ln-spike-conditioned-stimulus-law.md)
- [Spherical symmetry of a law](../consistency-of-the-spike-triggered-average/is-spherical.md)

## Proof depends on

- [Reflection symmetry of the stimulus given a spike](spike-conditioned-reflection.md)
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Change of variables for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)

## Sources

- E. J. Chichilnisky, A simple white noise analysis of neuronal light responses, Network: Comput. Neural Syst. 12 (2001), 199–213, equation (1) and the derivation that follows (not read; unverified). <https://doi.org/10.1080/713663221>
