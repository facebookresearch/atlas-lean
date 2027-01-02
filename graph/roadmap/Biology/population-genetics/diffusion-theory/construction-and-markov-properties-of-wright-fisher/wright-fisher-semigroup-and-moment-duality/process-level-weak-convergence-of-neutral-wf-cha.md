# Process-level weak convergence of neutral Wright–Fisher chains to the diffusion

Let $X^{(M)}$ be the neutral Wright–Fisher frequency chain on $M$ gene copies started at $x_M \to x$, and $Y^M$ the piecewise-linear interpolation of $t \mapsto X^{(M)}_{\lfloor tM \rfloor}$ on $[0, T]$. Then the laws of $Y^M$ on $C([0, T])$ converge weakly to the law of the neutral Wright–Fisher diffusion started at $x$.

This is convergence of the processes, stronger than [the generator form of the diffusion limit](../diffusion-limit-of-the-wright-fisher-model/tendsto-wf-generator.md) and than [the finite-dimensional convergence](finite-dimensional-convergence-of-rescaled-wf-ch.md).

## Depends on

- [Neutral Wright–Fisher transition matrix](../../../wright-fisher-markov-chain/wright-fisher.md)
- [Canonical Markov chain measure](../../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-measure.md)
- [Canonical path measure of the raw Wright–Fisher process](../construction-of-the-neutral-wright-fisher-diffus/raw-measure.md)
- [Continuous modified Wright–Fisher process](../construction-of-the-neutral-wright-fisher-diffus/modified-process.md)

## Proof depends on

- [Finite-dimensional convergence of rescaled neutral Wright–Fisher chains](finite-dimensional-convergence-of-rescaled-wf-ch.md), for the joint laws at generations $\lfloor tM \rfloor$.
- [Tightness of interpolated rescaled Wright–Fisher chains in C([0,T])](tightness-of-interpolated-rescaled-wf-chains-in.md), for tightness and the fourth-moment bound at arbitrary times.
- [Converging together in a pseudo-emetric space](../../../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md), for stability of weak convergence under errors vanishing in probability.
- [Continuous modification selected by Kolmogorov's theorem](../construction-of-the-neutral-wright-fisher-diffus/continuous-realization-2.md)
- [Modified process has the canonical coordinate laws](../construction-of-the-neutral-wright-fisher-diffus/map-restrict-modified-eq-coordinate.md)
- [Tightness plus finite-dimensional convergence gives weak convergence](../../../../../Probability/convergence-of-measures/weak-convergence-in-the-space-of-continuous-func/tendsto-continuous-path-of-tight-of-fins.md), for the uniform topology on $C([0,T])$.
- [Continuous mapping theorem on a Polish space](../../../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md), for weak convergence of image laws.

## Informally uses

- [Diffusion-approximation framework (process-level convergence)](../../../../../Probability/markov-chains/martingale-problems/diffusion-approximation-via-identified-limit-laws.md)

## Expansion

1. Vanishing interpolation error: for every nonempty finite set $I \subseteq [0,T]$, $\max_{t \in I} \lvert Y^M(t) - X^{(M)}_{\lfloor tM \rfloor} \rvert$ tends to zero in probability.
2. Weak convergence of the law of $\max_{0 \le t \le T} Y^M(t)$ to the law of the maximum of the neutral Wright–Fisher diffusion started at $x$ over $[0,T]$.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 10, Theorem 1.1.
- W. Feller, Diffusion processes in genetics, in *Proc. Second Berkeley Symp. Math. Statist. Probab.*, University of California Press (1951), 227–246, <http://digitalassets.lib.berkeley.edu/math/ucb/text/math_s2_article-17.pdf> (diffusion approximation).
