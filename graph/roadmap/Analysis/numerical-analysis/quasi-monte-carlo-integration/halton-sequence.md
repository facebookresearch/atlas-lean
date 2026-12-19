# Halton sequence

For an integer $d\ge1$, choose integers $b_1,\ldots,b_d\ge2$. The Halton sequence in these bases has points $x_i\in[0,1)^d$ with coordinates

$$
x_{ij}=\phi_{b_j}(i-1),\qquad i\ge1,\quad 1\le j\le d,
$$

where $\phi_{b_j}$ is the radical inverse in base $b_j$. Each coordinate is a van der Corput sequence. The prime-base choice is $b_j=p_j$, where $p_j$ is the $j$th prime in increasing order. The definition itself does not require coprimality.

## Depends on

- [Radical inverse in an integer base](radical-inverse.md)
- [Van der Corput sequence](van-der-corput-sequence.md)

## Sources

- H. Faure, P. Kritzer and F. Pillichshammer, [*From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules*](https://arxiv.org/pdf/1506.03764v1), Indag. Math. 26 (2015), 760–822, author version v1, §4.2, Definition 12, p. 51 (general bases).
- J. Dick, F. Y. Kuo and I. H. Sloan, [*High-dimensional integration: The quasi-Monte Carlo way*](https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf), Acta Numer. 22 (2013), §2.3, Example 2.4, p. 141 (first primes).
- H. Faure and C. Lemieux, [*Low-discrepancy sequences: Atanassov’s methods revisited*](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf), Math. Comput. Simulation 132 (2017), 236–256, in-press version, §1, p. 2 (one-based indexing for coprime bases).
- H. Niederreiter, [*Random Number Generation and Quasi-Monte Carlo Methods*](https://doi.org/10.1137/1.9781611970081), CBMS-NSF 63, SIAM (1992), §3.1, Definition 3.2, pp. 24–25 (not read; unverified).
