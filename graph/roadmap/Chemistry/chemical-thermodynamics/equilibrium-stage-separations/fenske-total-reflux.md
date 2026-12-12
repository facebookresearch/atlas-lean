# Fenske stage count at total reflux

An equilibrium contact multiplies the light-to-heavy mole ratio by the relative volatility. At total reflux the vapor leaving one contact supplies the composition used at the next, so these factors multiply up the column.

In a binary column at total reflux, number $N\ge 1$ ideal equilibrium contacts from bottom to top. Let $x_0\in(0,1)$ be the bottom liquid mole fraction of the light component, and $x_j$ its vapor mole fraction leaving contact $j$, also the liquid composition entering the next equilibrium step in the upward construction. There is no net product withdrawal. Count an equilibrium partial reboiler as a contact and a total condenser as none. If the light-to-heavy relative volatility at contact $j$ is $\alpha_j>0$, then, writing $O(x)=x/(1-x)$,

$$
\frac{O(x_N)}{O(x_0)}=\prod_{j=1}^{N}\alpha_j.
$$

Indeed the total-reflux operating line identifies adjacent compositions, and the equilibrium relation gives $O(x_j)=\alpha_j O(x_{j-1})$. Multiplication cancels every intermediate ratio. For constant $\alpha>1$ and target $x_D\in(x_0,1)$, the least number of whole contacts to reach **at least** $x_D$ in this model is

$$
\left\lceil\frac{\log(O(x_D)/O(x_0))}{\log\alpha}\right\rceil.
$$

For example, with $x_0=1/5$ and $\alpha=2$, two contacts give $x_2=1/2$ and three give $x_3=2/3$. A finite-reflux design does not have this operating line.

## Depends on

- [Binary relative volatility](binary-relative-volatility.md)

## Proof depends on

- [Binary relative volatility](binary-relative-volatility.md), for the single-contact odds relation.
- [External balance of a countercurrent cascade](external-balance-of-a-countercurrent-cascade.md), applied to a column section with no product draw and equal molar liquid and vapor traffic across the cut.

## Sources

- Phillip C. Wankat, *Separation Process Engineering*, 5th ed., [§7.1, Total Reflux: Fenske Equation](https://www.informit.com/articles/article.aspx?p=3167983&seqNum=2), Eqs. (7-1)–(7-10), especially the stage-volatility product (7-8a) and the count including the partial reboiler.
