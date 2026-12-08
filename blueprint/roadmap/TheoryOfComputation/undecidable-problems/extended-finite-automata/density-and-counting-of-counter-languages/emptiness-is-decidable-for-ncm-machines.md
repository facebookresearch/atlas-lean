# Emptiness is decidable for NCM machines

The emptiness problem asks whether a machine accepts no word at all. This page answers that question for nondeterministic one-way counter machines whose counters make a bounded number of reversals, and so also for deterministic ones.

A one-way $k$-counter machine $M$ reads a word over its input alphabet once from left to right with $k$ counters over the natural numbers that it can increment, decrement and test for zero, and $L(M)$ is the set of words it accepts. It is *deterministic* if its transition relation is a partial function, and *$l$-reversal-bounded* if in every accepting computation each counter alternates between increasing and decreasing at most $l$ times. $\mathrm{NCM}(k, l)$ and $\mathrm{DCM}(k, l)$ are the languages of nondeterministic, respectively deterministic, one-way $l$-reversal-bounded $k$-counter machines, and every deterministic machine is also a nondeterministic one. *Emptiness* asks, given such a machine $M$, whether $L(M) = \emptyset$, that is, whether $M$ accepts no word.

**Theorem.** Emptiness is decidable for these classes (Ibarra): for all $k$ and $l$, given a nondeterministic (in particular, a deterministic) one-way $l$-reversal-bounded $k$-counter machine $M$, it is decidable whether $L(M) = \emptyset$.

## Depends on

- [One-way reversal-bounded counter machines](one-way-reversal-bounded-counter-machines.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: Section 2.
