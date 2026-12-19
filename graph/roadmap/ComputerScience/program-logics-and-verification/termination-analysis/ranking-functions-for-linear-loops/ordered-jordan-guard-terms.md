# Ordered terms of a Jordan loop guard

Let $r,m$ be nonnegative integers. Consider the homogeneous loop $P_4$ with $r$ blocks and $m$ strict guard inequalities. Block $b$ has state $y_b\in\mathbb R^{s_b}$, a Jordan block $J_b$ of size $s_b\ge 1$ with eigenvalue $\mu_b>0$, and a real $m\times s_b$ guard matrix $B_b$. While $\sum_{b=1}^r B_b y_b>0$ componentwise, all blocks update simultaneously by $y_b:=J_b y_b$.

List the **distinct** eigenvalues as $\lambda_1<\cdots<\lambda_q$. For each $\ell$, let $n_\ell$ be the largest size of a block with eigenvalue $\lambda_\ell$. The ordered index set is

$$
I=\{(\ell,j):1\le\ell\le q,\ 1\le j\le n_\ell\},\qquad
(\ell,j)\succ(h,t)\iff \ell>h\ \text{or}\ (\ell=h\ \text{and}\ j>t).
$$

Write $\Pi_2(\ell,j)=j$. At iteration $i\ge 0$, the factor indexed by $(\ell,j)$ is

$$
w_{\ell j}(i)=\binom{i}{j-1}\lambda_\ell^{i-(j-1)},
$$

with value zero for $i<j-1$. In guard row $k$, collect the contributions to this factor from **all** blocks with that eigenvalue. With $z=(z_b)_{b=1}^r$ the initial state, the resulting linear form is defined by

$$
C_{k,(\ell,j)}z=
\sum_{b:\,\mu_b=\lambda_\ell}\ \sum_{0\le a\le s_b-j}
(B_b)_{ka}(z_b)_{a+j-1}.
$$

Here counts and indices are integers. Rows run from $1$ to $m$ and coordinates within each block start at $0$. Empty families of blocks or rows are allowed, with empty sums zero and the empty conjunction true.

## Depends on

- [Jordan block](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md)

## Sources

- A. Tiwari, [*Termination of Linear Programs*](https://www.csl.sri.com/users/tiwari/papers/cav04.pdf), CAV 2004, author's copy, §3, equation (1) (PDF p. 7), and §4, $P_4$, collection of equal factors, index order and projections (PDF pp. 8–9). The notation here distinguishes block numbers from indices of distinct eigenvalues and spells out the coefficient collection in coordinates.
