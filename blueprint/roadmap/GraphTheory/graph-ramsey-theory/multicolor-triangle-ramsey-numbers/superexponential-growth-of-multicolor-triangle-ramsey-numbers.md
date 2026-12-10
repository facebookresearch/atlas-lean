# Superexponential growth of multicolor triangle Ramsey numbers, as a statement

This is the statement that $R_k(3)^{1/k}\to+\infty$ as $k\to\infty$ through the natural numbers, where $R_k(3)$ is the least size of a complete graph in which every coloring of the edges with $k$ colors has a monochromatic triangle (colors need not all appear). The power is in the reals; its value at $k=0$ has no effect. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 9, as consequence (4) of Theorem 1.1 (p. 230; version of 6 August 2026). The source is a preprint; no published version is listed.

Erdős Problem 183, as its record on the Erdős Problems site states it, asks to "Determine" $\lim_{k\to\infty}R(3;k)^{1/k}$, and the record notes Erdős's offer of 100 dollars for showing that this limit is finite. Radziszowski's dynamic survey *Small Ramsey Numbers* (revision #18, 24 April 2026) gives $R_r(3)\ge(3.28\ldots)^r$ as the best known lower bound and states that the limit exists, "though it can be infinite" (§6.2(c),(e)). The Erdős Problems record states that the limit is infinite, "proved by an internal model at OpenAI", with the bound $R(3;k)\ge k^{(1/3-o(1))k}$ for all $k\ge2$ (record read 9 December 2026).

## Depends on

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)

## Proof depends on

- [Explicit lower bound for the multicolor triangle Ramsey number, as a statement](multicolor-triangle-ramsey-number-explic.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 9, "Super-exponential lower bounds for $R(3,\dots,3)$" (version of 6 August 2026; a preprint): Theorem 1.1 and its consequence (4), p. 230.
- S. P. Radziszowski, [*Small Ramsey Numbers*](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf), *Electronic Journal of Combinatorics*, Dynamic Survey DS1.18 (revision #18, 24 April 2026), §6.2(c),(e).
- [Erdős Problem 183](https://www.erdosproblems.com/183), read 9 December 2026.
- [Claimed statement: `erdos_183`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/I_MulticolorTriangleRamsey.lean#L18-L22)
