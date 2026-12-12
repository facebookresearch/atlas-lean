# Lau's fundamental theorem of exact aggregation

Aggregate demand can be written as a function of prices and finitely many symmetric index functions of individual attributes exactly when individual demand is linear in functions of attributes, with price-dependent coefficients.

**Setting.** Fix $n$ goods, an open set $\mathcal{A}\subseteq\mathbb{R}^k$ of household attributes (income included), and an individual demand $x:\mathbb{R}^n_{++}\times\mathcal{A}\to\mathbb{R}^n$ of class $C^1$. Assume $\mathcal A$ is connected and $H\ge L+1$. Suppose there are $L$ functionally independent symmetric $C^1$ index functions $g_1,\dots,g_L$ of $(A_1,\dots,A_H)\in\mathcal{A}^H$ and a $C^1$ function $F$ with

$$
\sum_{h=1}^{H}x(p,A_h)=F\bigl(p,g_1(A_1,\dots,A_H),\dots,g_L(A_1,\dots,A_H)\bigr)\quad\text{for all }p,A_1,\dots,A_H .
$$

**Theorem (Lau 1982; Jorgenson, Lau and Stoker 1982).** Then there are functions $h_0,\dots,h_L$ of prices and $\psi_1,\dots,\psi_L$ of attributes such that

$$
x(p,A)=h_0(p)+\sum_{l=1}^{L}h_l(p)\,\psi_l(A),
$$

and aggregate demand depends on attributes only through the sums $\sum_h\psi_l(A_h)$. Conversely every such linear form aggregates exactly with $g_l=\sum_h\psi_l(A_h)$, after dropping redundant $\psi_l$ if functionally independent indices are required.

## Depends on

- [Rank of a demand system](demand-system-rank.md)

## Proof depends on

None.

## Expansion

- Differentiate the aggregation identity with respect to the attributes of one household; symmetry of the indices gives the same functional form for every household.
- Use functional independence of the indices to show that attribute derivatives of individual demand lie in a fixed L-dimensional space spanned by price functions.
- Integrate in the attributes to obtain the linear form, and verify the converse directly.

## Sources

- [Lau (1982), A note on the fundamental theorem of exact aggregation, Economics Letters 9](https://doi.org/10.1016/0165-1765(82)90002-7)
- Jorgenson, Lau and Stoker (1982), The transcendental logarithmic model of aggregate consumer behavior, Advances in Econometrics 1.
