# Gerschgorin discs along the diagonal-to-matrix homotopy

Let $n\ge1$, let $A=(a_{ij})$ be an $n\times n$ complex matrix, and for $1\le i\le n$ let $r_i=\sum_{j\ne i}|a_{ij}|$ and

$$D_i=\{z\in\mathbb C: |z-a_{ii}|\le r_i\}$$

be its Gerschgorin discs. Let $A_0=\operatorname{diag}(a_{11},\ldots,a_{nn})$ be the diagonal matrix with the same diagonal as $A$, and for $t\in[0,1]$ let

$$A(t)=A_0+t\,(A-A_0),$$

the matrix with diagonal entries $a_{ii}$ and off-diagonal entries $t\,a_{ij}$, so that $A(0)=A_0$ and $A(1)=A$. For every $t\in[0,1]$ and every $i$, the $i$-th Gerschgorin disc of $A(t)$ is

$$\{z\in\mathbb C: |z-a_{ii}|\le t\,r_i\}\subseteq D_i ,$$

a disc with the same centre as $D_i$; at $t=0$ it is the single point $a_{ii}$. Consequently, for every $t\in[0,1]$, every eigenvalue of $A(t)$ lies in $D_1\cup\cdots\cup D_n$.

## Depends on

None.

## Proof depends on

- [Gerschgorin's circle theorem](../gerschgorin-circle-theorem.md)

## Related topics

- [The diagonal-to-matrix homotopy keeps its eigenvalue count in an isolated union of discs](homotopy-keeps-its-eigenvalue-count-in-an-isolated-union.md)

## Sources

- Y. Saad, [*Numerical Methods for Large Eigenvalue Problems*](https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf), revised edition, SIAM, 2011, §3.4, proof of Theorem 3.12, p. 79, the matrices $A(t)=D+tH$, $0\le t\le1$, with $D$ the diagonal and $H$ the off-diagonal part of $A$ (introduced in the proof of Theorem 3.11, p. 78), whose discs at $t=0$ have radius $0$ and centres $a_{ii}$.
- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §4, p. 623: in the proof of Proposition 6, for $0\le t\le1$ the $i$-th disc of $A(t)$ is contained in the $i$-th disc of $A$, both centred at $a_{ii}$; in the proof of Proposition 5, part (1) of Theorem 4 puts the eigenvalues of every $A(t)$ in the union of the discs of $A$.
