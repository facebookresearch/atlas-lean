# Ghouila–Houri equicoloring criterion for total unimodularity

An integer matrix is totally unimodular if and only if every subset of its rows can be signed with $\pm 1$ so that every column sum lies in $\{-1, 0, 1\}$.

Let $m, n \ge 0$ and let $A \in \mathbb{Z}^{m \times n}$. Recall that $A$ is **totally unimodular** if every square submatrix of $A$ has determinant in $\{-1, 0, 1\}$. The following three conditions are equivalent:

1. $A$ is totally unimodular.
2. For every subset of rows $R \subseteq \{1, \dots, m\}$, there exists $s \in \{-1, 1\}^R$ such that

$$
\sum_{i \in R} s_i A_{ij} \in \{-1, 0, 1\} \qquad \text{for every } j \in \{1, \dots, n\}.
$$

3. For every subset of columns $K \subseteq \{1, \dots, n\}$, there exists $t \in \{-1, 1\}^K$ such that

$$
\sum_{j \in K} A_{ij} t_j \in \{-1, 0, 1\} \qquad \text{for every } i \in \{1, \dots, m\}.
$$

For $m = 0$ or $n = 0$ all three conditions hold vacuously.

## Expansion

Statement prerequisites:

- [Totally unimodular systems have integer solutions](../../../LinearAlgebra/not-yet-classified/exists-int-vec.md)

Proof prerequisites:

- [Totally unimodular systems have integer solutions](../../../LinearAlgebra/not-yet-classified/exists-int-vec.md)

## Sources

- A. Ghouila-Houri, "Caractérisation des matrices totalement unimodulaires", *Comptes Rendus Hebdomadaires des Séances de l'Académie des Sciences* 254 (1962), 1192–1194, <https://gallica.bnf.fr/ark:/12148/bpt6k32062/f1250.item>
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 19, <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 4, <https://doi.org/10.1007/978-3-319-11008-0>
