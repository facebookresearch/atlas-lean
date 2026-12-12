# Foley existence of Lindahl equilibrium and core inclusion

In an economy where public goods are produced from private goods under constant returns, an equilibrium with personalized public-good prices exists, and no coalition using only its own endowments can improve on any such allocation.

**Setting.** There are $n$ consumers, $\ell$ private goods and $k$ public goods. Consumer $i$ has endowment $\omega_i\in\mathbb R^\ell_{>0}$ and continuous, convex, strictly monotone preferences on $\mathbb R^\ell_{\ge0}\times\mathbb R^k_{\ge0}$. Technology is a closed convex cone $Y\subset\mathbb R^\ell_{\le0}\times\mathbb R^k_{\ge0}$ of input-output pairs $(-z,y)$, with $(0,y)\in Y$ only for $y=0$. For the existence claim assume that all public goods are jointly producible: there is $(-z_0,y_0)\in Y$ with $y_0\gg0$ and $z_0\ll\sum_i\omega_i$. Use this viability condition in the auxiliary private-copy economy. An allocation $(x_1,\dots,x_n,y,z)$ is feasible if $\sum_ix_i+z=\sum_i\omega_i$ and $(-z,y)\in Y$. A Lindahl equilibrium is a feasible allocation with prices $p\in\mathbb R^\ell_{\ge0}$ and personalized prices $q_i\in\mathbb R^k_{\ge0}$ such that

$$
\Big(\sum_iq_i\Big)\cdot y^{\prime}-p\cdot z^{\prime}\le0\quad\text{for all }(-z^{\prime},y^{\prime})\in Y,\qquad \Big(\sum_iq_i\Big)\cdot y-p\cdot z=0,
$$

and each $(x_i,y)$ is a most preferred bundle subject to $p\cdot x_i^{\prime}+q_i\cdot y^{\prime}\le p\cdot\omega_i$. A coalition $S$ blocks a feasible allocation if, using $\sum_{i\in S}\omega_i$ and $Y$ alone, it can produce an allocation strictly preferred by every member.

**Theorem (Foley 1970).**

1. A Lindahl equilibrium exists.
2. Every Lindahl equilibrium allocation lies in the core: no coalition blocks it.

## Expansion

- Item 1: build the associated private-goods economy in which each consumer buys a personal copy of the public goods, apply a fixed-point existence argument, and impose the consistency that all copies are equal.
- Item 2: if $S$ blocks with $(x^{\prime},y^{\prime},z^{\prime})$, sum the strict budget violations over $S$, use $q_j\ge0$ for $j\notin S$ to bound by total public-good prices, and contradict zero maximal profit on the cone $Y$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Foley (1970), Lindahl solution and the core of an economy with public goods, Econometrica: [doi:10.2307/1909241](https://doi.org/10.2307/1909241)
