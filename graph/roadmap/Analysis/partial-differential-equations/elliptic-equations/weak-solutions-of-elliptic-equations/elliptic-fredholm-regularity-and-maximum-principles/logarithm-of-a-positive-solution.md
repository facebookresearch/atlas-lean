# The logarithm of a positive solution has bounded energy

Write $B_\rho$ for the open ball of radius $\rho$ about the origin of $\mathbb R^n$. Let
$Lv=-\sum_{i,j}(a^{ij}v_{x_i})_{x_j}+\sum_ib^iv_{x_i}+cv$ be an operator with measurable coefficients on $B_2$ that satisfy $\sum_{i,j}a^{ij}\xi_i\xi_j\ge\theta|\xi|^2$ for all $\xi\in\mathbb R^n$ and $|a^{ij}|,|b^i|,|c|\le\Lambda$ almost everywhere, where $\theta>0$. There is a constant $C$ that depends only on $n$, $\theta$ and $\Lambda$ such that every [weak solution](../is-weak-solution-on.md) $v\in H^1(B_2)$ of $Lv=0$ in $B_2$ with $v\ge\varepsilon$ almost everywhere, for some constant $\varepsilon>0$, satisfies

$$
\int_{B_1}|D\log v|^2\,dx\le C .
$$

With the mean $k$ of $\log v$ over $B_1$ it follows that

$$
\bigl|\{x\in B_1:|\log v(x)-k|>s\}\bigr|\le\frac Cs\qquad(s>0),
$$

after an enlargement of $C$ that depends only on $n$.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1(U)$](../mem-h1-on.md)

## Proof depends on

- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md)
- [Chain rule for Sobolev compositions](../../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/chain-rule-for-sobolev-compositions.md)

## Expansion

First find the locator of the corresponding estimate in Moser's paper. The proof tests the equation with a squared cutoff divided by $v$.

## Sources

- J. Moser, On Harnack's theorem for elliptic differential equations, *Comm. Pure Appl. Math.* 14 (1961), 577–591, <https://doi.org/10.1002/cpa.3160140329> (not read; unverified), for the estimate of the logarithm of a positive solution.
- The statement in this form and its proof are derived here.
