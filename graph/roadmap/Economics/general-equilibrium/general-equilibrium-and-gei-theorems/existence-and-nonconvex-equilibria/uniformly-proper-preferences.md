# Uniformly proper preferences

Uniform properness bounds marginal rates of substitution in infinite-dimensional commodity spaces: one fixed open cone around a properness vector describes directions of loss that make every agent strictly worse at every bundle.

**Setting.** Let $L$ be a real vector lattice with positive cone $L_+$, endowed with a linear topology $\tau$, and let the consumption set be $L_+$. A preference is a complete preorder $\succsim$ on $L_+$; a non-ordered preference is a correspondence $P:L_+\rightrightarrows L_+$ with $x\notin P(x)$.

**Definition (Properness cone).** For $v\in L_+\setminus\{0\}$ and a $\tau$-open neighborhood $U$ of $0$, let

$$
\Gamma(v,U)=\{\alpha v-\alpha z:\alpha>0,\ z\in U\}.
$$

**Definition (Uniform properness).** A preference $\succsim$ is uniformly $\tau$-proper with properness vector $v$ if there is a $\tau$-open neighborhood $U$ of $0$ such that for every $x\in L_+$

$$
\big(x-\Gamma(v,U)\big)\cap\{y\in L_+:y\succsim x\}=\varnothing .
$$

A non-ordered preference $P$ is uniformly $\tau$-proper with properness vector $v$ if there is such a $U$ with $(x+\Gamma(v,U))\cap L_+\subseteq P(x)$ for every $x\in L_+$.

The neighborhood $U$ does not depend on $x$; that uniformity is what bounds marginal rates of substitution. A production set $Y\subseteq L$ is uniformly proper with vector $v$ if $y-\Gamma(v,U)\subseteq Y$ for all $y\in Y$. In $L=\mathbb{R}^{\ell}$ with $v\gg 0$, every preference with $y\ll x\Rightarrow x\succ y$ is uniformly proper, taking $U$ to be an open ball of radius smaller than $\min_h v_h$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Zame (1987), Competitive Equilibria in Production Economies with an Infinite-Dimensional Commodity Space, Econometrica 55, 1075-1108](https://doi.org/10.2307/1911262)
- [Aliprantis, Brown and Burkinshaw (1987), Edgeworth Equilibria, Econometrica 55, 1109-1137](https://doi.org/10.2307/1911263)
