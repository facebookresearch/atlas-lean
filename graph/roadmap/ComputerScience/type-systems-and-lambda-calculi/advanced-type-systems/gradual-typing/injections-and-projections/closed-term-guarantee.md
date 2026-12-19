# The gradual guarantee for closed cast terms

Let $c:A\sqsubseteq A'$ be a type precision derivation. Suppose the closed terms $M,M'$ satisfy

$$\varnothing\Vdash M\sqsubseteq M':c,$$

where $\varnothing$ denotes the empty context. Thus $M$ is no more precise than $M'$.

Then $\mathrm{gradual}(M,M')$ holds. In particular, if the more precise term $M'$ admits reductions of every finite length, so does $M$.

## Depends on

- [The cast calculus with injections and projections](calculus.md)
- [Precision in the injection and projection calculus](precision.md)
- [Gradual behaviour of two terms](gradual-behaviour.md)

## Proof depends on

- The fundamental theorem for the step-indexed logical relation: syntactic term precision entails logical relatedness in both directions.
- In each direction, logical relatedness at index $k+1$ gives the corresponding direction of semantic approximation at $k$ for every natural number $k$.
- Semantic approximation at $k$ holds in the first direction if both terms reach values, or $M'$ reaches blame, or $M$ admits a reduction of exactly $k$ steps, and in the second direction under the same alternatives with the last one for $M'$. If both directions hold for every $k$, then $\mathrm{gradual}(M,M')$ holds; the argument uses determinism of one-step reduction and irreducibility of values and blame.

## Sources

- J. G. Siek, [*Gradual Guarantee via Step-Indexed Logical Relations in Agda*](https://arxiv.org/pdf/2412.03125v1), EPTCS 413 (2024), pp. 27–42, doi:10.4204/EPTCS.413.3 (published version, read in the EPTCS copy on arXiv), §3, Fig. 2 and `gradual`, p. 32 (hypothesis and conclusion); §§5–6, Fig. 3 and `fundamental`, pp. 33–40 (logical relation and fundamental theorem); §7, pp. 40–41 (semantic approximation, `LR⇒sem-approx`, `sem-approx⇒GG`, `LR⇒GG` and `gradual-guarantee`).
