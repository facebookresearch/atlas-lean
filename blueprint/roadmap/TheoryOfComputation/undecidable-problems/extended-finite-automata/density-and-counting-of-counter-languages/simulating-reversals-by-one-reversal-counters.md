# Simulating reversals by one-reversal counters

In a reversal-bounded counter machine a counter may switch between increasing and decreasing several times. This page answers how many counters that switch only once are needed to take the place of one counter with a given number of reversals.

A one-way $k$-counter machine reads its input once from left to right with $k$ counters over the natural numbers that it can increment, decrement and test for zero, and it is *deterministic* if its transition relation is a partial function. It is *$l$-reversal-bounded* if in every accepting computation each counter alternates between increasing and decreasing at most $l$ times, and a counter *making $l$ reversals* is one that alternates in this way at most $l$ times. $\mathrm{DCM}(k, l)$ denotes the languages of deterministic one-way $l$-reversal-bounded $k$-counter machines, and $\lceil x \rceil$ is the least integer not smaller than $x$.

**Theorem.** A counter making $l \ge 1$ reversals can be simulated by $\lceil (l+1)/2 \rceil$ counters making one reversal each, so for instance $\mathrm{DCM}(1, 3) \subseteq \mathrm{DCM}(2, 1)$.

## Depends on

- [One-way reversal-bounded counter machines](one-way-reversal-bounded-counter-machines.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Section 2.
