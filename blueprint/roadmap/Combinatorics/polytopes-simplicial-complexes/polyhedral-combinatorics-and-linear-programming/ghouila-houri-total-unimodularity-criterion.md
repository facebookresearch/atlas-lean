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

## Proof idea

Equivalence of (2) and (3) follows immediately from transposition, which preserves total unimodularity. For (2) $\Rightarrow$ (1), proceed by induction on the order $k$ of a square submatrix $B$ of $A$. For $k = 1$, taking $R$ to be a single row shows every entry of $A$ lies in $\{-1, 0, 1\}$. For $k \ge 2$, if $\det(B) \ne 0$, by the induction hypothesis every $(k - 1) \times (k - 1)$ cofactor of $B$ lies in $\{-1, 0, 1\}$, so $y^\top = e_1^\top \operatorname{adj}(B) \in \{-1, 0, 1\}^k$ satisfies $y^\top B = \det(B) e_1^\top \ne 0$. Hence $y \ne 0$, so $R = \operatorname{supp}(y) = \{i : y_i \ne 0\}$ is nonempty and any Ghouila–Houri signing $s \in \{-1, 1\}^R$ (extended by $0$ outside $R$) is nonzero and satisfies $s \equiv y \pmod{2}$. Since $B$ is nonsingular, $s^\top B \ne 0$; its entries $2, \dots, k$ lie in $\{-1, 0, 1\}$ and are even (as $s^\top B \equiv y^\top B = \det(B) e_1^\top \pmod{2}$), so they are $0$, leaving $s^\top B = \pm e_1^\top$. Therefore $s = \pm y / \det(B)$, and comparing any nonzero coordinate gives $1 = 1 / |\det(B)|$, hence $|\det(B)| = 1$. For (1) $\Rightarrow$ (2), fix $R$ and let $u = A_R^\top \mathbf{1}$ and consider the totally unimodular polytope of $z \in [0, 1]^R$ satisfying $\lfloor u_j / 2 \rfloor \le (A_R^\top z)_j \le \lceil u_j / 2 \rceil$ for each $j$; since $z = \frac{1}{2} \mathbf{1}$ is feasible, integrality of vertices yields $z \in \{0, 1\}^R$, and $s = 2z - \mathbf{1} \in \{-1, 1\}^R$ satisfies $A_R^\top s \in \{-1, 0, 1\}^n$.

## Depends on

- [Totally unimodular systems have integer solutions](../../../LinearAlgebra/not-yet-classified/exists-int-vec.md)

## Proof depends on

- [Totally unimodular systems have integer solutions](../../../LinearAlgebra/not-yet-classified/exists-int-vec.md)

## Sources

- A. Ghouila-Houri, "Caractérisation des matrices totalement unimodulaires", *Comptes Rendus Hebdomadaires des Séances de l'Académie des Sciences* 254 (1962), 1192–1194, <https://gallica.bnf.fr/ark:/12148/bpt6k32062/f1250.item>
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 19, <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 4, <https://doi.org/10.1007/978-3-319-11008-0>
