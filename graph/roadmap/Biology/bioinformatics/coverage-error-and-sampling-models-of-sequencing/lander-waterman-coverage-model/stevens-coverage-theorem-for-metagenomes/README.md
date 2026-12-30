# Stevens' coverage theorem for metagenomes

A read from another species cannot close a gap in the target genome. In a sample of $N$ reads,
[the sampling model](../read-law.md) assigns each read independently to the target with
probability $p$. The [gap census](../measure-real-target-gap-count-eq.md) gives the distribution
of the number of gaps left by the target reads. Its proof counts
[specified reads followed by gaps](../measure-real-set-of-forall-target-gap.md) and uses
inclusion–exclusion.

Zero gaps can mean that no read came from the target at all. The formula for
[complete coverage of the target](../measure-real-target-covered-eq.md) excludes these samples.
For $p=1$ and $N\ge 1$, the [pure-target law](../measure-real-target-gap-count-one.md)
identifies the census with [Stevens' gap distribution](../../../../../Probability/point-processes/random-coverings-of-the-circle/measure-real-gap-count-eq.md)
for independent uniform arcs of equal length. In that case zero gaps means
[complete coverage of the circle](../../../../../Probability/point-processes/random-coverings-of-the-circle/measure-real-covers-circle-eq.md).

## Sources

- W. L. Stevens, *Solution to a geometrical problem in probability*, Annals of Eugenics 9 (1939), pp. 315–320 (not read; unverified).
- M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67 (2013), pp. 1141–1161, §2.1, Theorem 1, §2.2, Corollary 1 and §4.1 (not read; unverified).
