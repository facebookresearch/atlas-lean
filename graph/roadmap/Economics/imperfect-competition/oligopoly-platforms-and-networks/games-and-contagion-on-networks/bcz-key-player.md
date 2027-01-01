# Key player and intercentrality

In the linear-quadratic network game on a symmetric network, removing player $i$ lowers aggregate equilibrium effort by $\alpha b_i^2/m_{ii}$, so the key player whose removal hurts activity most is the one with maximal intercentrality.

**Setting.** Let $G\ge 0$ be symmetric with $g_{ii}=0$, $n\ge 2$, $\alpha>0$, $\lambda\ge 0$ and $\lambda\rho(G)<1$. Write $M=(I-\lambda G)^{-1}=(m_{ij})$, $b=M\mathbf 1$, and $X^*(G)=\sum_i x_i^*=\alpha\mathbf 1^{\top}b$ for aggregate equilibrium effort. Let $G^{[-i]}$ be the $(n-1)\times(n-1)$ matrix obtained by deleting row and column $i$; since $\rho(G^{[-i]})\le\rho(G)$, its game also has a unique equilibrium (for $n=2$ the game of one player, whose effort is $\alpha$).

**Theorem (Ballester, Calvó-Armengol and Zenou 2006).** For every player $i$,

$$
X^*(G)-X^*(G^{[-i]})=\alpha\,\frac{b_i^2}{m_{ii}} ,
$$

where $m_{ii}\ge 1$. Consequently a player $i^*$ minimises $X^*(G^{[-i]})$ over $i$ if and only if it maximises the intercentrality $c_i=b_i^2/m_{ii}$.

## Expansion

- Apply the Schur-complement formula to $I-\lambda G$: for $j,k\ne i$, the inverse of the principal submatrix satisfies $m_{jk}(G^{[-i]})=m_{jk}-m_{ji}m_{ik}/m_{ii}$.
- Sum over $j,k\ne i$ and use $\sum_{j,k}m_{ji}m_{ik}/m_{ii}=(\sum_j m_{ji})(\sum_k m_{ik})/m_{ii}$ to collect the removed row and column terms.
- Use symmetry of $M$ to identify $\sum_j m_{ji}=\sum_k m_{ik}=b_i$, and multiply by $\alpha$ via the Bonacich equilibrium formula.

## Depends on

- [Ballester–Calvó-Armengol–Zenou equilibrium as Bonacich centrality](bcz-bonacich-equilibrium.md)

## Proof depends on

- [Ballester–Calvó-Armengol–Zenou equilibrium as Bonacich centrality](bcz-bonacich-equilibrium.md)
- [Bonacich centrality](bonacich-centrality.md)

## Sources

- Ballester, C., Calvó-Armengol, A. and Zenou, Y. (2006). Who's who in networks. Wanted: the key player. Econometrica 74(5), 1403–1417. [doi:10.1111/j.1468-0262.2006.00709.x](https://doi.org/10.1111/j.1468-0262.2006.00709.x)
