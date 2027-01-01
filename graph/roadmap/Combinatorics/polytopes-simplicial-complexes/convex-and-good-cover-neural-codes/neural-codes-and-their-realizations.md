# Neural codes

For $n\in\mathbb N$, let $[n]$ be a set of $n$ neuron labels. A **neural code** on these labels is an arbitrary set

$$
\mathcal C\subseteq 2^{[n]}.
$$

Its members are called codewords. A codeword $\sigma\in\mathcal C$ is maximal when no codeword strictly contains it. There is no downward-closure or nonemptiness requirement. Because $2^{[n]}$ is finite, every neural code can also be listed as a finite set of codewords.

## Remarks

The source's claims beyond the statement above. [Realization of a neural code](realizes.md) is the source's Definition 2.1(2), while its Remark 2.2 gives the [pointwise realization criterion](realizes-iff.md). For the existence of a realization by open sets, see p. 46 of the source and the [open-realization theorem](exists-open-realization.md), which gives the stronger Lean form in every positive Euclidean dimension.

## Sources

- A. Chen, F. Frick and A. Shiu, "Neural codes, decidability, and a new local obstruction to convexity", *SIAM Journal on Applied Algebra and Geometry* 3 (2019), 44–66, doi:10.1137/18M1186563, Definition 2.1 and Remark 2.2.
