# Elliott–Golub–Jackson cross-holdings and cascades

With cross-holdings among organisations and discontinuous failure costs, equilibrium values form a lattice, and in large random networks cascades are confined to an intermediate window of diversification: too few or too many counterparties both stop contagion.

**Setting.** There are $n$ organisations. $C=(c_{ij})$ with $c_{ij}\ge 0$, $c_{ii}=0$ and $\sum_i c_{ij}<1$ gives the share of $j$ held by $i$; $\hat C$ is diagonal with $\hat C_{jj}=1-\sum_i c_{ij}$. Base asset holdings $D\ge 0$ and prices $p>0$ give primitive values $Dp$. Organisation $i$ fails when its value falls below a threshold $\underline v_i$ and then loses $\beta_i>0$. Market values solve

$$
v=A\big(Dp-b(v)\big),\qquad A=\hat C(I-C)^{-1},\qquad b_i(v)=\beta_i\mathbf 1\{v_i<\underline v_i\}.
$$

**Theorem (Elliott, Golub and Jackson 2014).**

1. $A$ is nonnegative and column-stochastic, and the set of solutions $v$ is a nonempty complete lattice with a greatest and a least element.
2. For a primitive-value shock confined to a single organisation, secondary failures must lie among organisations reachable from the initial failure along dependency paths. If the expected size of that reachable set is $o(n)$, the expected failed fraction tends to zero. Also, a cascade stops with the initial failure if its loss, including any initiating primitive-asset shock, leaves every other organisation above its threshold. These are separate reachability and exposure conditions; mean degree alone does not imply either one.

## Expansion

- Column sums: $\mathbf 1^{\top}\hat C=\mathbf 1^{\top}(I-C)$, so $\mathbf 1^{\top}A=\mathbf 1^{\top}$; nonnegativity follows from the Neumann series of $(I-C)^{-1}$.
- The map $v\mapsto A(Dp-b(v))$ is monotone increasing because $b$ is decreasing in $v$, so Tarski's fixed-point theorem gives the lattice of solutions.
- Without a giant component ($d\le 1$) failures stay in finite clusters; with many counterparties each exposure $c/d$ is too small for one failure to cross the threshold, so the initial failure does not propagate.

## Depends on

None.

## Proof depends on

None.

## Sources

- Elliott, M., Golub, B. and Jackson, M. O. (2014). Financial networks and contagion. American Economic Review 104(10), 3115–3153. [doi:10.1257/aer.104.10.3115](https://doi.org/10.1257/aer.104.10.3115)
