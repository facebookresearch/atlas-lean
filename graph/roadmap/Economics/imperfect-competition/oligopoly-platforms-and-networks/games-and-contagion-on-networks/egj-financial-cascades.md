# Elliott–Golub–Jackson cross-holdings and cascades

With cross-holdings among organisations and discontinuous failure costs, equilibrium values form a lattice, and a cascade from one failure is limited by two separate conditions: how many organisations depend on the failed one along a path, and whether their exposures are large enough to push them below their thresholds. Hence too few and too many counterparties can both stop contagion.

**Setting.** There are $n$ organisations. $C=(c_{ij})$ with $c_{ij}\ge 0$, $c_{ii}=0$ and $\sum_i c_{ij}<1$ gives the share of $j$ held by $i$; $\hat C$ is diagonal with $\hat C_{jj}=1-\sum_i c_{ij}$. Base asset holdings $D\ge 0$ and prices $p>0$ give primitive values $Dp$. Organisation $i$ fails when its value falls below a threshold $\underline v_i$ and then loses $\beta_i>0$. Market values solve

$$
v=A\big(Dp-b(v)\big),\qquad A=\hat C(I-C)^{-1},\qquad b_i(v)=\beta_i\mathbf 1\{v_i<\underline v_i\}.
$$

**Theorem (Elliott, Golub and Jackson 2014).**

1. $A$ is nonnegative and column-stochastic, and the set of solutions $v$ is a nonempty complete lattice with a greatest and a least element.
2. Start with all organisations solvent and, after a negative primitive-value shock confined to a single organisation, iterate failures from above. Then secondary failures must lie among organisations reachable from the initial failure along dependency paths. If the expected size of that reachable set is $o(n)$, the expected failed fraction tends to zero. Also, a cascade stops with the initial failure if its loss, including any initiating primitive-asset shock, leaves every other organisation above its threshold. These are separate reachability and exposure conditions; mean degree alone does not imply either one.

**Few and many counterparties.** Organisation $i$ depends directly on $j$ if $c_{ij}>0$.

- Few: let the direct dependencies be random, each ordered pair being one independently with probability $d/n$, where $d\le1$ is fixed. Then the expected size of the set reachable from the initial failure is $o(n)$, so the expected failed fraction tends to zero.
- Many: let $\sum_ic_{ij}\le c<1$ and $c_{ij}\le c/d$ for all $i,j$, as when each organisation's shares are spread evenly over at least $d$ holders. Let $\ell$ be the fall in the primitive asset value of the first organisation plus its failure cost, before multiplication by $A$, and let every other organisation start at least $s>0$ above its threshold. If $d\ge c\ell/((1-c)s)$, no other organisation fails.

## Expansion

- Column sums: $\mathbf 1^{\top}\hat C=\mathbf 1^{\top}(I-C)$, so $\mathbf 1^{\top}A=\mathbf 1^{\top}$; nonnegativity follows from the Neumann series of $(I-C)^{-1}$.
- The map $v\mapsto A(Dp-b(v))$ is monotone increasing because $b$ is decreasing in $v$, so Tarski's fixed-point theorem gives the lattice of solutions.
- For item 2, bound the set of organisations reachable from the initial failure, and compare each exposure with the distance to the threshold. The mean number $d$ of counterparties decides neither: $d=1$ allows a single directed cycle through all $n$ organisations, and with small enough buffers even an exposure $c/d$ spread over many counterparties makes the next one fail.
- Few counterparties: when the reachable set is explored organisation by organisation, each has at most a binomial number, with parameters $n$ and $d/n$, of new direct dependents. So the size of the set is at most the total progeny of a branching process with mean $d\le1$, which dies out, and for every $\eta>0$ the probability of at least $\eta n$ organisations tends to zero.
- Many counterparties: for $i\ne j$ one has $A_{ij}\le\sum_{k\ge1}(C^k)_{ij}\le\frac cd\sum_{k\ge1}c^{k-1}=\frac c{(1-c)d}$, so every other value falls by at most $\frac{c\ell}{(1-c)d}\le s$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Elliott, M., Golub, B. and Jackson, M. O. (2014). Financial networks and contagion. American Economic Review 104(10), 3115–3153. [doi:10.1257/aer.104.10.3115](https://doi.org/10.1257/aer.104.10.3115)
