# Local testability of the left-right Cayley expander code

Let $\sigma_1 > 0$. There is
$\lambda_0 > 0$ such that for every $r \in \mathbb{N}$ there is $\kappa > 0$ with the following
property. Let $G$ be a finite group, a labelled symmetric generating family $(g_i)_{i < r}$ of $G$
that is a $\lambda_0$-expander, $C \subseteq \mathbb{F}_2^r$ a linear code that is agreement
testable with constant $\sigma_1$, and $f$ a function from the $N$ squares of the left-right Cayley
complex to $\mathbb{F}_2$. If $d$ is the Hamming distance from $f$ to the left-right Cayley expander
code of $C$, and $m$ is the number of $g \in G$ whose local view of $f$ has a row or a column
outside $C$, then $\kappa\, d / N \le m / |G|$.

## Sources

- after Theorem 4.5 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1, for the vertex tester of Definition 4.3, with the same family on both sides.
