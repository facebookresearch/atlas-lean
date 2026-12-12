# Neal's annealed importance sampling is unbiased for normalizing-constant ratios

On general state spaces, annealed importance sampling is importance sampling on path space against a target built from time-reversed kernels, which gives unbiased estimates of normalizing-constant ratios and of target expectations of terminal observables.

**Theorem (Neal).** Let $(E,\mathcal{E})$ be a standard Borel space with a $\sigma$-finite reference measure, and let $f_0,\dots,f_n\ge0$ be unnormalized densities with $Z_j=\int f_j\in(0,\infty)$, where $f_n$ is the starting density and $f_0$ the target, and $f_j>0$ wherever $f_{j-1}>0$. For $j=1,\dots,n-1$ let $T_j$ be a Markov kernel leaving $\pi_j=f_j/Z_j$ invariant, and let $\tilde T_j$ be its time reversal with respect to $\pi_j$, defined by $\pi_j(dx)T_j(x,dx')=\pi_j(dx')\tilde T_j(x',dx)$ (it exists on standard Borel spaces). Draw $x_{n-1}\sim\pi_n$, then $x_{j-1}\sim T_j(x_j,\cdot)$ for $j=n-1,\dots,1$, and set $w=\prod_{j=1}^{n}f_{j-1}(x_{j-1})/f_j(x_{j-1})$. Then $w\,Z_n/Z_0$ is the Radon–Nikodym derivative, on the path space $E^n$, of the law

$$
\pi_0(dx_0)\,\tilde T_1(x_0,dx_1)\cdots\tilde T_{n-1}(x_{n-2},dx_{n-1})
$$

with respect to the law of the simulated path. Consequently $E[w]=Z_0/Z_n$, and $E[w\,h(x_0)]=(Z_0/Z_n)\int h\,d\pi_0$ for every $h\in L^1(\pi_0)$.

The finite-state result [unbiasedness of the SMC-sampler normalizing-constant estimate](../../monte-carlo-and-importance-sampling/smc-sampler-unbiasedness-of-the-normalizing-cons.md) contains the scalar identity $E[w]=Z_0/Z_n$ as its one-particle case with reversed invariant kernels; the content here is the general path-space change of measure, which also gives the terminal-observable identity. A common choice is the geometric path $f_j\propto f_0^{\beta_j}f_n^{1-\beta_j}$, and the identity is a discrete-time analogue of [Jarzynski's nonequilibrium work equality](../../../../../StatisticalMechanics/nonequilibrium-fluctuation-relations/jarzynski-and-crooks-relations/jarzynski-nonequilibrium-work-equality.md).

## Expansion

Let $\Gamma$ denote the law of the simulated path, $\pi_n(dx_{n-1})T_{n-1}(x_{n-1},dx_{n-2})\cdots T_1(x_1,dx_0)$. Write $w=\frac{f_0(x_0)}{f_1(x_0)}\prod_{j=1}^{n-1}\frac{f_j(x_j)}{f_{j+1}(x_j)}$ after regrouping, and for a bounded measurable $F$ on paths prove $E[wF]=\frac{Z_0}{Z_n}\int F\,d\tilde\Gamma$, with $\tilde\Gamma$ the reversed law, by moving one factor at a time: the measure identity $\pi_j(dx_j)T_j(x_j,dx_{j-1})=\pi_j(dx_{j-1})\tilde T_j(x_{j-1},dx_j)$, multiplied by the density ratio $f_{j-1}(x_{j-1})/f_j(x_{j-1})$, turns the forward step from level $j$ into a reversed step with marginal $\pi_{j-1}$ times $Z_{j-1}/Z_j$. After $n-1$ steps the constants telescope to $Z_0/Z_n$; take $F\equiv1$ and $F=h(x_0)$, extending to $h\in L^1(\pi_0)$ by monotone convergence.

## Depends on

None.

## Proof depends on

- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Sources

- R. M. Neal, *Annealed importance sampling*, Statistics and Computing 11(2) (2001), 125–139, <https://doi.org/10.1023/A:1008923215028>.
