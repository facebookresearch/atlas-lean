# A partial combinatory algebra has constant and pairing combinators

Let $(A, \cdot)$ be a [partial combinatory algebra in Frey's sense](functionally-complete-discrete-combinatory-objects.md), with application associating to the left.

**Lemma.** There are elements $k, p, p_0, p_1 \in A$ such that, for all $a, b \in A$, the applications $k \cdot a \cdot b$ and $p \cdot a \cdot b$ are defined and

$$
k \cdot a \cdot b = a, \qquad p_0 \cdot (p \cdot a \cdot b) = a, \qquad p_1 \cdot (p \cdot a \cdot b) = b .
$$

## Depends on

- [Functionally complete discrete combinatory objects](functionally-complete-discrete-combinatory-objects.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion breaks down the proof. The source recalls these elements after its definition of a partial combinatory algebra without proof and refers to the book of van Oosten cited below, §1.1 (not read; unverified), whose partial combinatory algebras are the classical ones (pp. 1 and 6).

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: after Definition 2.7, p. 6.
- J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Elsevier, 2008, §1.1 (not read; unverified), which the source cites for these elements.
