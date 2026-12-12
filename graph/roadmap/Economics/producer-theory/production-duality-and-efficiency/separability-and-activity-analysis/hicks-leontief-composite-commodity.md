# Hicks-Leontief composite commodity theorem

If the prices of a group of goods always move in proportion, the group can be treated as a single good: its value at reference prices is demanded as if by a consumer with a well-behaved utility over the composite and the other goods.

**Setting.** Goods split as $x=(x_A,x_B)\in\mathbb{R}^a_+\times\mathbb{R}^b_+$. Let $u$ be continuous and nondecreasing on $\mathbb{R}^{a+b}_+$. Group prices are $p_B=\theta p_B^0$ with fixed $p_B^0\in\mathbb{R}^b_{++}$ and scalar $\theta>0$; $p_A\in\mathbb{R}^a_{++}$ and income $m>0$. The composite quantity is $X_B=p_B^0\cdot x_B$.

**Theorem (Leontief 1936; Hicks 1939).** Define

$$
U(x_A,X)=\max\{u(x_A,x_B):x_B\ge 0,\ p_B^0\cdot x_B\le X\},\qquad X\ge 0.
$$

Then:

1. $U$ is continuous and nondecreasing, and quasiconcave if $u$ is.
2. $(x_A^*,x_B^*)$ maximizes $u$ subject to $p_A\cdot x_A+\theta p_B^0\cdot x_B\le m$ iff $(x_A^*,p_B^0\cdot x_B^*)$ maximizes $U$ subject to $p_A\cdot x_A+\theta X\le m$ and $x_B^*$ attains $U(x_A^*,p_B^0\cdot x_B^*)$.
3. Hence the composite demand correspondence is the Marshallian demand correspondence of $U$ and is homogeneous of degree zero. If $u$ is also locally nonsatiated, every optimal composite bundle exhausts its budget. Where the resulting demand is single valued and smooth under this additional condition, it satisfies Slutsky symmetry and negative semidefiniteness.

## Depends on

- [Utility-maximizing (Marshallian) demand](../../../consumer-theory/duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Utility-maximizing (Marshallian) demand](../../../consumer-theory/duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)
- [Existence of Marshallian demand for continuous utility](../../../consumer-theory/marshallian-demand/exists-is-marshallian-demand.md)

## Sources

- Leontief (1936), Composite commodities and the problem of index numbers, Econometrica 4(1), 39-59: [doi:10.2307/1907120](https://doi.org/10.2307/1907120)
- Hicks (1939), Value and Capital, Clarendon Press (cited from the original book).
