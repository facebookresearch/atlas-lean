# General equilibrium oligopoly with shareholder representation

There is a unit mass of workers $I_W$, a unit mass of owners $I_O$ and $J$ firms. There are two goods, a consumer good
with price $p$ and leisure with price $w$. Each worker has $T$ hours and no other assets, and a utility $U(C_i, L_i)$ of
consumption and labor supply that is twice continuously differentiable with $U_C > 0$, $U_L < 0$, $U_{CC} < 0$,
$U_{LL} < 0$ and $U_{CL} \le 0$. Owners are divided uniformly into $J$ groups, the owners of group $j$ holding the share
$1 - \phi + \phi/J$ of firm $j$ and $\phi/J$ of each other firm, for a diversification parameter $\phi \in [0, 1]$, so an
owner $i$ of group $j$ has financial wealth $W_i = J(1 - \phi + \phi/J)\pi_j + \sum_{k \ne j}\phi\,\pi_k$; owners value only
consumption, $U_O(C_i) = C_i$. Firm $j$ hires $L_j$ and produces $F(L_j)$, where $F$ is twice continuously differentiable
with $F' > 0$ and $F(0) \ge 0$, and earns $\pi_j = pF(L_j) - wL_j$.

A *competitive equilibrium relative to* $(L_1, \dots, L_J)$ is a price system $(w, p)$ and an allocation such that each
worker's $(C_i, L_i)$ maximizes $U$ subject to $pC_i \le wL_i$, each owner consumes $C_i = W_i/p$, labor supply
$\int_{I_W} L_i\,di$ equals $\sum_j L_j$, and total consumption equals $\sum_j F(L_j)$. A *price function*
$(W(\cdot), P(\cdot))$ assigns to every plan vector $L$ prices that, with some allocation, form a competitive equilibrium
relative to $L$. A *Cournot–Walras equilibrium with shareholder representation* is a price function, an allocation and
a plan vector $L^*$ such that the prices $(W(L^*), P(L^*))$ and the allocation are a competitive equilibrium relative to
$L^*$, and $L^*$ is a pure-strategy Nash equilibrium of the game among the $J$ firms in which firm $j$ chooses
$L_j \in [0, T]$ and receives

$$\frac{\pi_j}{p} + \lambda\sum_{k \ne j}\frac{\pi_k}{p}, \qquad \lambda = \frac{(2 - \phi)\phi}{(1 - \phi)^2 J + (2 - \phi)\phi},$$

with $p = P(L)$, $w = W(L)$ and $\pi_j = pF(L_j) - wL_j$. This payoff is a positive multiple of the share-weighted average
of the owners' indirect utilities $W_i/p$, the weights being the groups' shares in firm $j$; collecting the coefficients
of $\pi_j$ and of each $\pi_k$ in that average gives $\lambda$.

## Depends on

- [Pure-strategy Nash equilibrium](../../../../GameTheory/not-yet-classified/part-02/strategic-game/is-nash.md)

## Proof depends on

None.

## Sources

- J. Azar and X. Vives, "General equilibrium oligopoly and ownership structure", *Econometrica* 89(3):999–1048, 2021, <https://doi.org/10.3982/ECTA17906>, Section 3.1 (the economy, the ownership structure, footnote 18 and the derivation of the objective with
  the weight $\lambda$), pp. 1008–1009, and Section 3.2, Definitions 1 and 2, p. 1010.
