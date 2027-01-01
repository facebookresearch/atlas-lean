# Radical inverse and the van der Corput sequence

Let $b\ge2$ be an integer. Write an integer $i\ge0$ in base $b$ as $i=\sum_{k\ge0}d_k(i)b^k$, with digits $d_k(i)\in\{0,\ldots,b-1\}$ of which finitely many are nonzero. The *radical inverse* of $i$ in base $b$ is

$$
\phi_b(i)=\sum_{k\ge0}d_k(i)b^{-k-1}\in[0,1),
$$

the number obtained by reflecting the digits of $i$ about the radix point. The *van der Corput sequence* in base $b$ is $\phi_b(0),\phi_b(1),\phi_b(2),\ldots$; with indices that start at one, its $i$th term is $\phi_b(i-1)$.

## Depends on

None.

## Sources

- J. Dick, F. Y. Kuo and I. H. Sloan, High-dimensional integration: the quasi-Monte Carlo way, *Acta Numerica* 22 (2013), 133–288, author copy <https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf>: §2.3, Definition 2.2 and Example 2.3, p. 141.
- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): §1, p. 2, the van der Corput sequence with indices that start at one.
