# Independent events sufficient for lucky Ben-Or epochs

Fix $n\ge2$, $0\le f<n/2$, an input assignment and a strong adversary for Ben-Or’s protocol. Let $L_r$ mean that epoch $r$ is lucky: all tosses actually made in rounds $2r$ and $2r+1$ agree with their respective favourable bits. There is a realization of the execution law with mutually independent events $E_r$ for $r\ge1$ such that

$$
E_r\subseteq L_r,\qquad \Pr(E_r)=2^{-2n}.
$$

Consequently for any integers $s,m\ge1$,

$$
\Pr\left(\bigcap_{r=s}^{s+m-1}L_r^{\mathrm c}\right)\le (1-2^{-2n})^m.
$$

Almost surely infinitely many epochs are lucky. The events $L_r$ themselves need not be assumed independent.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Lucky epochs in Ben-Or's protocol](ben-or-lucky-epoch.md) defines the favourable bit at the time of a toss.
- [Round majorities](ben-or-round-majority.md) count the estimates at entry, not the current estimates.

## Proof depends on

- [Fresh comparison bits for adaptively scheduled tosses](fresh-comparison-bits-for-adaptive-tosses.md)
- [Correct processes start every Ben-Or round](ben-or-progress.md), so the first collection times in the favourable-bit rule are finite.
- [Second Borel–Cantelli lemma for independent measurable sets](../../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md) applied to the sufficient events.
- Events determined by disjoint finite sets of independent coordinates are mutually independent.

## Expansion

Check the timing convention in the source, including a toss at the first collection tick. Use one comparison bit per process and round, keeping the unused bits in each event. Allow steps from different epochs to interleave.

## Sources

- M. K. Aguilera and S. Toueg, *The correctness proof of Ben-Or’s randomized consensus algorithm*, Distributed Computing 25 (2012), for the protocol setting.
