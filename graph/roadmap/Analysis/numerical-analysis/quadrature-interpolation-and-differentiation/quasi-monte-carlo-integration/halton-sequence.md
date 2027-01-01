# Halton sequence

Let $d\ge1$ and let $b_1,\ldots,b_d\ge2$ be integers. The *Halton sequence* in the bases $b_1,\ldots,b_d$ is the sequence $x_1,x_2,\ldots$ of points of $[0,1)^d$ whose coordinates are

$$
x_{ij}=\phi_{b_j}(i-1)\qquad(i\ge1,\ 1\le j\le d),
$$

where $\phi_b$ is the radical inverse in base $b$. When no bases are named, $b_j$ is the $j$th prime.

The definition allows any bases. The results on the distribution of the sequence assume that the bases are pairwise coprime.

## Depends on

- [Radical inverse and the van der Corput sequence](radical-inverse-and-van-der-corput-sequence.md)

## Sources

- J. Dick, F. Y. Kuo and I. H. Sloan, High-dimensional integration: the quasi-Monte Carlo way, *Acta Numerica* 22 (2013), 133–288, author copy <https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf>: §2.3, Example 2.4, p. 141, for the first $d$ primes.
- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): §1, p. 2, for pairwise coprime bases.
- H. Faure, P. Kritzer and F. Pillichshammer, From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules, *Indagationes Mathematicae* 26 (2015), 760–822, author version <https://arxiv.org/abs/1506.03764v1>: §4.2, Definition 12, p. 51, for any integer bases (not read; unverified).
