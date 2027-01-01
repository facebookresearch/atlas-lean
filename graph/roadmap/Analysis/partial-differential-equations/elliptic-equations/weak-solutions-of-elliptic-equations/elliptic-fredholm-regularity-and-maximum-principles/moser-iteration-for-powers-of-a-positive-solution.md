# Moser iteration for all small powers of a positive solution

Write $B_\rho$ for the open ball of radius $\rho$ about the origin of $\mathbb R^n$. Let
$Lv=-\sum_{i,j}(a^{ij}v_{x_i})_{x_j}+\sum_ib^iv_{x_i}+cv$ be an operator with measurable coefficients on $B_1$ that satisfy $\sum_{i,j}a^{ij}\xi_i\xi_j\ge\theta|\xi|^2$ for all $\xi\in\mathbb R^n$ and $|a^{ij}|,|b^i|,|c|\le\Lambda$ almost everywhere, where $\theta>0$. There are constants $C\ge1$ and $\gamma>0$ that depend only on $n$, $\theta$ and $\Lambda$ with the following property.

Let $v\in H^1(B_1)$ be a [weak solution](../is-weak-solution-on.md) of $Lv=0$ in $B_1$ with $v\ge\varepsilon$ almost everywhere for some constant $\varepsilon>0$. Then for $f=v$ and for $f=1/v$, for all $0<p\le1$ and all $\frac12\le\rho'<\rho\le1$,

$$
\operatorname*{ess\,sup}_{B_{\rho'}}f\le\Bigl(\frac C{(\rho-\rho')^{\gamma}}\int_{B_\rho}f^p\,dx\Bigr)^{1/p}.
$$

The constants do not depend on $\varepsilon$.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1(U)$](../mem-h1-on.md)

## Proof depends on

- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md)
- [Chain rule for Sobolev compositions](../../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/chain-rule-for-sobolev-compositions.md)

## Expansion

First find the locator of the corresponding estimates in Moser's paper and compare the statement with Theorem 8.17 of the book of Gilbarg and Trudinger. The proof tests the equation with powers of $v$ times a cutoff and iterates a reverse Hölder inequality; the exponents are chosen so that they stay away from $1$.

## Sources

- J. Moser, On Harnack's theorem for elliptic differential equations, *Comm. Pure Appl. Math.* 14 (1961), 577–591, <https://doi.org/10.1002/cpa.3160140329> (not read; unverified), for the iteration of a reverse Hölder inequality for positive solutions and their inverses.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, <https://doi.org/10.1007/978-3-642-61798-0>, Section 8.6, Theorem 8.17, pp. 194–196 (not read; unverified), for the iteration for subsolutions.
- The statement in this form and its proof are derived here.
