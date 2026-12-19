# Danilov-Koshevoy-Murota equilibrium with indivisible goods

Danilov, Koshevoy and Murota showed that competitive equilibrium exists in economies with indivisible goods and money when all valuations are discretely concave with respect to one common unimodular system of edge directions.

**Setting.** There are $K$ kinds of indivisible goods with bundles in $\mathbb{Z}^{K}$, a perfectly divisible money, and agents $i=1,\dots,n$ with quasilinear utility $u_i(x)+m$, where $u_i:\mathbb{Z}^{K}\to\mathbb{R}\cup\{-\infty\}$ has finite nonempty effective domain $\operatorname{dom}u_i$. Demand at $p\in\mathbb{R}^{K}$ is $D_i(p)=\arg\max_{x\in\mathbb{Z}^{K}}\{u_i(x)-p\cdot x\}$. A finite set $\mathcal{D}\subseteq\mathbb{Z}^{K}$ is unimodular if every linearly independent subset of $\mathcal{D}$ is a lattice basis of $\mathbb{Z}^{K}\cap\operatorname{span}_{\mathbb{R}}$ of that subset. A finite set $A\subseteq\mathbb{Z}^{K}$ is $\mathcal{D}$-convex if $A=\operatorname{conv}A\cap\mathbb{Z}^{K}$ and every edge of $\operatorname{conv}A$ is parallel to an element of $\mathcal{D}$.

**Theorem (Danilov, Koshevoy and Murota 2001).** Let $\mathcal{D}$ be unimodular. Suppose each $u_i$ is concave-extensible (it agrees on $\operatorname{dom}u_i$ with its concave closure and $\operatorname{dom}u_i=\operatorname{conv}(\operatorname{dom}u_i)\cap\mathbb{Z}^{K}$) and $D_i(p)$ is $\mathcal{D}$-convex for every $p$. Then for every $\omega\in\sum_i\operatorname{dom}u_i$ there are $p^*\in\mathbb{R}^{K}$ and $x_i^*\in D_i(p^*)$ with

$$
\sum_{i=1}^{n}x_i^*=\omega .
$$

For $\mathcal{D}=\{e_k\}\cup\{e_k-e_{k'}\}$, the unimodular system of $M^\natural$-concave (gross substitutes) valuations, this gives equilibrium existence for gross substitutes.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Pass to concave closures $\hat u_i$ on $\mathbb{R}^{K}$; equilibrium prices are subgradients of the supremal convolution of the $\hat u_i$ at $\omega$, which exist by concavity.
- Show that at such a price the real-valued aggregate demand $\operatorname{conv}\sum_iD_i(p)$ contains $\omega$.
- Use unimodularity of the common edge system to prove that a Minkowski sum of $\mathcal{D}$-convex sets is $\mathcal{D}$-convex, so integer $\omega$ splits into integer demands.

## Sources

- [Danilov, Koshevoy and Murota (2001), Discrete convexity and equilibria in economies with indivisible goods and money, Mathematical Social Sciences 41, 251-273](https://doi.org/10.1016/s0165-4896(00)00071-8)
