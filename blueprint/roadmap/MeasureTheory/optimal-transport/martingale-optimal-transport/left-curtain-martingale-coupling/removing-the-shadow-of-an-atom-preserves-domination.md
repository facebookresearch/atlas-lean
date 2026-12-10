# Removing the shadow of an atom preserves domination

In the notation of the [shadow](the-shadow-of-a-measure.md), let $\delta$ be an atom with $\delta \preceq_E \eta$ and $\eta \le \nu$. Then $\eta - S^\eta(\delta) \le \nu - S^\nu(\delta)$.

## Depends on

- [The shadow of a measure](the-shadow-of-a-measure.md)

## Proof depends on

- [The shadow of an atom](the-shadow-of-an-atom.md)

## Proof route

The proof writes $S^\nu(\delta) = (G_\nu)_\# \lambda|_Q$ for a quantile interval $Q = [a, b]$ and $S^\eta(\delta) = ((G_\nu)_\# \lambda|_{Q'}) \wedge \eta$ for an interval $Q' = [a', b']$ of quantile coordinates of $\nu$, and uses that equal masses and barycenters force $Q \subseteq Q'$. Then

$$\eta - S^\eta(\delta) \le \nu - (G_\nu)_\# \lambda|_{Q'} \le \nu - (G_\nu)_\# \lambda|_Q.$$

A proof must establish that inclusion by comparing the two slices through their quantile functions: in the case $b' < b$ (the other case being symmetric), that $S^\eta(\delta)$ is strictly smaller than $S^\nu(\delta)$ in the stochastic order, so the barycenters differ, including the degenerate case where $G_\nu$ is constant on part of $[b', b]$ and the two slices can coincide.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, Lemma 4.11 and its proof.
