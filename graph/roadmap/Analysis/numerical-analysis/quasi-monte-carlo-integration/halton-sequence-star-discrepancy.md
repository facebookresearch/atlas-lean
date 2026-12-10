# Star discrepancy of the Halton sequence

This node is still to be broken down. It covers the Halton sequence and its low-discrepancy bound.

**Definitions.** For an integer base $b\ge2$, write $i\ge0$ as $i=\sum_{k\ge0}d_k(i)b^k$, with digits $d_k(i)\in\{0,\dots,b-1\}$ and finitely many nonzero digits. The *radical inverse* is

$$\phi_b(i)=\sum_{k\ge0}d_k(i)b^{-k-1}\in[0,1),$$

the digits reflected about the radix point. The *van der Corput sequence* is $x_i=\phi_b(i-1)$ for $i\ge1$. Let $p_j$ be the $j$-th prime. The *Halton sequence* in dimension $d$ is

$$x_{ij}=\phi_{p_j}(i-1),\qquad i\ge1,\quad 1\le j\le d.$$

**Theorem.** Fix $d\ge1$. For every $n\ge1$, the first $n$ points have [star discrepancy](star-discrepancy.md) satisfying

$$nD_n^*\le\frac1{d!}\prod_{j=1}^d\left(\frac{\lfloor p_j/2\rfloor\log n}{\log p_j}+d\right)+\sum_{k=0}^{d-1}\frac{p_{k+1}}{k!}\prod_{j=1}^k\left(\frac{\lfloor p_j/2\rfloor\log n}{\log p_j}+k\right),$$

where an empty product is $1$. In particular $D_n^*=O(n^{-1}(\log n)^d)$ as $n\to\infty$. Thus Halton is a low-discrepancy sequence; its equal-weight rule integrates a fixed function of bounded Hardy–Krause variation with error $O(n^{-1}(\log n)^d)$ by the [Koksma–Hlawka inequality](koksma-hlawka-inequality.md).

The construction $x_{ij}=\phi_{b_j}(i-1)$ in integer bases $b_1,\dots,b_d\ge2$ is uniformly distributed if and only if the bases are pairwise coprime. For integers $a_1,\dots,a_d\ge0$ and $m=\prod_j p_j^{a_j}$, any $m$ consecutive Halton points contain exactly one point in each box

$$\prod_{j=1}^d[\ell_jp_j^{-a_j},(\ell_j+1)p_j^{-a_j}),\qquad 0\le\ell_j<p_j^{a_j},\quad\ell_j\in\mathbb Z.$$

This follows by prescribing the last $a_j$ digits of the index in each base and applying the Chinese remainder theorem, as in Niederreiter's proof of Theorem 3.6. Taking $a_j=0$ outside a subset $u$ gives boxes with sides $[0,1)$ outside $u$. In dimension two, any $2^a3^b$ consecutive points put exactly one point in each of the $2^a3^b$ corresponding rectangles.

## Expansion

A good expansion separates the radical-inverse and Halton definitions, the consecutive-block stratification, the van der Corput discrepancy bound (Niederreiter's Theorem 3.6 with dimension one), and the multidimensional bound above. Faure and Lemieux, §2, give Atanassov's proof scheme; their §6 explains the version with $\lfloor b_j/2\rfloor$ and no even-base correction term.

## Depends on

- [Star discrepancy](star-discrepancy.md)
- [Koksma–Hlawka inequality](koksma-hlawka-inequality.md), for the Hardy–Krause variation and integration-error bound.

## Proof depends on

- [Star discrepancy](star-discrepancy.md)
- [Koksma–Hlawka inequality](koksma-hlawka-inequality.md), for the integration-error bound.

## Sources

- H. Faure, P. Kritzer and F. Pillichshammer, From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules, *Indagationes Mathematicae* 26 (2015), 760–822, author version <https://arxiv.org/abs/1506.03764v1>: §4.2, Theorem 45, p. 51 (uniform distribution if and only if the bases are pairwise coprime) and Theorem 48, p. 52 (Atanassov's explicit bound for the Halton sequence in pairwise coprime bases $b_1, \dots, b_s$; the theorem above is its case $s = d$, $b_j = p_j$, the first $d$ primes). Theorem numbers and pages refer to this fixed author version.
- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): §1 (indexing from $n=1$), Theorem 1(i), §2 (proof) and §6 (the variant using $\lfloor b_j/2\rfloor$).
- H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional Conference Series in Applied Mathematics 63, SIAM, Philadelphia, 1992: §3.1, Definitions 3.1–3.2 (pp. 24–25), Theorem 3.6 and its proof (p. 29, including the exact count in consecutive blocks), and the quasi-Monte Carlo error rate on p. 32.
- J. Dick, F. Y. Kuo and I. H. Sloan, High-dimensional integration: the quasi-Monte Carlo way, *Acta Numerica* 22 (2013), 133–288, author copy <https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf>: §2.3, Example 2.4, Halton in the first $d$ primes and its integration-error bound.
