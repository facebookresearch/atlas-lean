# Universality is undecidable for NCM(1, 1) machines

The universality problem asks whether a machine accepts every word over its input alphabet. This page answers that question for nondeterministic one-way machines with a single counter that may switch from increasing to decreasing only once.

A one-way $k$-counter machine $M$ reads a word over its input alphabet $\Sigma$ once from left to right with $k$ counters over the natural numbers that it can increment, decrement and test for zero, and $L(M)$ is the set of words it accepts. It is *$l$-reversal-bounded* if in every accepting computation each counter alternates between increasing and decreasing at most $l$ times. $\mathrm{NCM}(1, 1)$ is the class of languages of nondeterministic one-way $1$-reversal-bounded $1$-counter machines, so in an accepting computation the counter cannot increase again after it decreases. *Universality* asks, given $M$, whether $L(M) = \Sigma^*$, where $\Sigma^*$ is the set of all words over $\Sigma$.

**Theorem.** In the setting above, universality is undecidable for $\mathrm{NCM}(1, 1)$ (a classical result quoted in the source).

## Depends on

- [One-way reversal-bounded counter machines](one-way-reversal-bounded-counter-machines.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Section 1.
