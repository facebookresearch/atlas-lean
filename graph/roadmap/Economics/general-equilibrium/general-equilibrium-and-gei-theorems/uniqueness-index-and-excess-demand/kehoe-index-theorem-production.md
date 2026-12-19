# Kehoe index theorem with production

In regular economies with constant-returns activity analysis production, equilibrium indices sum to one, so equilibrium is unique whenever every equilibrium has index plus one.

**Setting.** There are $\ell\ge 2$ goods. Consumers' aggregate excess demand $\xi:\mathbb{R}^\ell_{++}\to\mathbb{R}^\ell$ is $C^1$, homogeneous of degree zero, satisfies Walras' law, is bounded below, and $\|\xi(p)\|\to\infty$ as $p$ approaches the boundary. Technology is a matrix $A\in\mathbb{R}^{\ell\times m}$ of activities including free disposal. Assume no free production: $\{Ay:y\ge0\}\cap\mathbb{R}^{\ell}_{+}=\{0\}$, together with the source's technology conditions for finite equilibrium activity representations. An equilibrium is $(p,y)$ with $p\in\mathbb{R}^\ell_{++}$, $p_\ell=1$, $y\in\mathbb{R}^m_+$ and

$$
p^\top A\le 0,\qquad \xi(p)=Ay .
$$

It is regular if active activities ($y_j>0$) earn zero profit, inactive ones earn negative profit, and the matrix below is nonsingular. Let $J$ be $D\xi(p)$ with the last row and column deleted and $B$ the active columns of $A$ with the last row deleted. Define

$$
\operatorname{index}(p,y)=\mathrm{sgn}\det\begin{pmatrix}-J&B\-B^\top&0\end{pmatrix}.
$$

**Theorem (Kehoe 1980).** If every equilibrium is regular, there are finitely many equilibria and

$$
\sum_{(p,y)}\operatorname{index}(p,y)=+1 .
$$

Hence if every equilibrium has index $+1$, the equilibrium is unique.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Formulate equilibrium as a zero of a continuous map on the price simplex combining excess demand and profit conditions.
- At a regular equilibrium compute the local degree of that map and identify it with the bordered determinant above.
- Homotope to an economy with a unique, index-one equilibrium using the boundary behavior of $\xi$, and apply invariance of degree.

## Sources

- [Kehoe, T. J. (1980). An Index Theorem for General Equilibrium Models with Production. Econometrica 48, 1211-1232.](https://doi.org/10.2307/1912179)
