# Krylov–Safonov Harnack inequality on balls

Let $n\ge1$, $\theta>0$ and $\Lambda\ge\theta$. There is a constant $C$ that depends only on $n$, $\theta$ and $\Lambda$ such that the following holds for every ball $B_{2R}(y)\subset\mathbb R^n$ with $0<R\le1$. Let
$Lu=-\sum_{i,j}a^{ij}u_{x_ix_j}+\sum_ib^iu_{x_i}+cu$ be an operator in [nondivergence form](nondivergence-uniformly-elliptic-operator.md) with measurable coefficients on $B_{2R}(y)$ that satisfy $a^{ij}=a^{ji}$, $\sum_{i,j}a^{ij}\xi_i\xi_j\ge\theta|\xi|^2$ for all $\xi\in\mathbb R^n$ and $|a^{ij}|,|b^i|,|c|\le\Lambda$. If $u\in W^{2,n}(B_{2R}(y))$ is nonnegative and $Lu=0$ almost everywhere, then

$$
\sup_{B_R(y)}u\le C\inf_{B_R(y)}u .
$$

Here $u$ is taken continuous, as is possible for functions in $W^{2,n}$.

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)

## Proof depends on

- [Superlevel sets of nonnegative supersolutions in nondivergence form decay like a power](measure-estimate-for-nonnegative-supersolutions.md)
- [From Harnack inequalities on small balls to connected sets](harnack-inequality-along-chains-of-balls.md)

## Expansion

First check the assumptions on the lower-order coefficients against the cited corollary. The proof applies the measure estimate to $u$ and to a multiple of a constant minus $u$ on small balls.

## Sources

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, <https://doi.org/10.1007/978-3-642-61798-0>, Section 9.8, Corollary 9.25, p. 250 (not read; unverified), for the inequality.
- The proof given with this page is derived here.
