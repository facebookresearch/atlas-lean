# Acceptable outputs of SVP, compared with every nonzero lattice vector

Let $\gamma \ge 1$
be a real number and let $b$ be a basis of $\mathbb{R}^n$, with the Euclidean norm, generating the
lattice $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$. Then a vector $v \in \mathbb{R}^n$ is
an acceptable output of $\mathrm{SVP}_\gamma$ on the input $b$, that is, $v \in L$, $v \ne 0$
and $\|v\| \le \gamma\,\lambda_1(L)$, if and only if $v \in L$, $v \ne 0$ and

$$\|v\| \le \gamma\,\|w\| \quad \text{for every nonzero } w \in L.$$

Here $\lambda_1(L)$, the first minimum of $L$, is the infimum of the norms of the nonzero vectors
of $L$.

## Sources

- derived here, after D. Micciancio and S. Goldwasser, *Complexity of Lattice Problems: A Cryptographic Perspective*, Springer, 2002, Chapter 1, Definition 1.3 (p. 18), read in the sample chapter posted on the first author's page for the book.
