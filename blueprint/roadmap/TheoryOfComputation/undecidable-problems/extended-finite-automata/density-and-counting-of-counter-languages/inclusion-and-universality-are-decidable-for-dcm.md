# Inclusion and universality are decidable for DCM

The inclusion problem asks whether every word one machine accepts is also accepted by a second machine. The universality problem asks whether a machine accepts every word. This page answers both questions for deterministic one-way counter machines whose counters make a bounded number of reversals.

A one-way $k$-counter machine $M$ reads a word over its input alphabet $\Sigma$ once from left to right with $k$ counters over the natural numbers that it can increment, decrement and test for zero, and $L(M)$ is the set of words it accepts. It is *deterministic* if its transition relation is a partial function, and *$l$-reversal-bounded* if in every accepting computation each counter alternates between increasing and decreasing at most $l$ times. $\mathrm{DCM}(k, l)$ is the class of languages of deterministic one-way $l$-reversal-bounded $k$-counter machines. *Inclusion* asks, given two such machines $M_1$ and $M_2$, whether $L(M_1) \subseteq L(M_2)$. *Universality* asks, given one such machine $M$, whether $L(M) = \Sigma^*$, where $\Sigma^*$ is the set of all words over $\Sigma$; this is the inclusion $\Sigma^* \subseteq L(M)$, and $\Sigma^*$ is accepted by a deterministic machine that uses no counter.

**Theorem.** For all $k$ and $l$, given two deterministic one-way $l$-reversal-bounded $k$-counter machines $M_1$ and $M_2$, it is decidable whether $L(M_1) \subseteq L(M_2)$, and in particular whether $L(M_2) = \Sigma^*$. That is, for deterministic machines, universality and inclusion are decidable for these classes (Ibarra).

## Depends on

- [One-way reversal-bounded counter machines](one-way-reversal-bounded-counter-machines.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: Section 2.
- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Section 1.
