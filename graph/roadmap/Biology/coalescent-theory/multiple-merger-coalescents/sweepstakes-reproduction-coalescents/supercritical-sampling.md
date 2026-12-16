# The supercritical sampling model

**The supercritical sampling model** as a Cannings model: the `N` individuals have i.i.d.
numbers of potential offspring with law `p` (`offspringLaw p N`); if they total at least `N`,
then `N` of them sampled uniformly at random without replacement form the next generation
(Schweinsberg 2003, Section 1.3), and otherwise the population is unchanged (Eldon 2026,
Definition 2.8). Schweinsberg leaves the family sizes arbitrary in that case (p. 113, after
Eq. (10)), which by his Lemma 5 does not affect his limit theorems when `E X_1 > 1`. One
generation is the law of the parent map, with the children in uniformly random
order: given the potential offspring numbers `x` the parent map is `f` with probability
`sampleWeight x f`, so the parent map `f` has probability
`∑' x, (∏ i, p (x i)) * sampleWeight x f` (`supercriticalSampling_law_apply`). The law is
exchangeable in the children because `sampleWeight x f` depends on `f` only through the offspring
numbers, and in the parents because the potential offspring numbers are i.i.d.
