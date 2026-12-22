# Discretization of a hypothesis class under a loss

Let $X$ and $Y$ be measurable spaces, $\mathcal D$ a family of probability measures on $X$, $H$ and $H'$ classes of measurable maps $X\to Y$, and $\ell:Y\times Y\to[0,\infty)$ a loss. For $\varepsilon>0$, call $H'$ an $\varepsilon$-discretization of $H$ relative to $\mathcal D$ and $\ell$ if all three conditions hold:

1. For every integer $n\ge 1$ and every $0<\delta<1$, there is an integer $M\ge 1$ such that for every $\mu\in\mathcal D$, a sample $(x_1,\ldots,x_n)$ of independent draws from $\mu$ has at most $M$ distinct vectors $(g(x_1),\ldots,g(x_n))$ as $g$ ranges over $H'$, with probability at least $1-\delta$. The events in this condition are assumed measurable.
2. For each $h\in H$, there is a $g\in H'$ with $\ell(g(x),h(x))\le\varepsilon$ for every $x\in X$.
3. For each $g\in H'$, there is an $h\in H$ with $\ell(g(x),h(x))\le\varepsilon$ for every $x\in X$.

In both pointwise conditions, the member of $H'$ occupies the first argument of the loss.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Hopkins, D. M. Kane, S. Lovett, and G. Mahajan, "Realizable learning is all you need", TheoretiCS 3 (2024), Article 2, doi:10.46298/theoretics.24.2, Section 6.1, Definition 6.2, p. 26.
