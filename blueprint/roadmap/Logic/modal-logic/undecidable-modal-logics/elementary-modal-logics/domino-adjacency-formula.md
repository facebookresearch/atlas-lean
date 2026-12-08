# Modal encoding of domino adjacencies

For a [domino system](square-torus-domino-tiling.md) $\mathcal D=(D,D_H,D_V)$, take a fresh propositional letter $P_d$ for each $d\in D$, distinct from the grid letters of [$\tau_2$](tau-two-grid-label-formula.md). With $i,j\in\{0,1,2\}$, $i^+=(i+1)\bmod 3$, and $j^+=(j+1)\bmod 3$, define $\lambda^{\mathcal D}$ as the conjunction of the following formulas for all $i,j$:

$$
\begin{aligned}
 &P_{ij}\to\bigvee_{d\in D}P_d,\\
 &\bigwedge_{d\in D}\left((P_d\wedge P_{ij})\to\Box\left(P_{i^+j}\to\bigvee_{d':(d,d')\in D_H} P_{d'}\right)\right),\\
 &\bigwedge_{d\in D}\left((P_d\wedge P_{ij})\to\Box\left(P_{ij^+}\to\bigvee_{d':(d,d')\in D_V} P_{d'}\right)\right).
\end{aligned}
$$

An empty disjunction is $\bot$ and an empty conjunction is $\top$. These formulas require a tile label at every grid point labelled $P_{ij}$ and enforce the two adjacency relations along the indicated edges.

## Depends on

- [Domino systems on square tori](square-torus-domino-tiling.md)
- [The modal grid-label formula τ₂](tau-two-grid-label-formula.md)
- [Modal formulas](../../kripke-semantics/formula.md)
- [Conjunction](../../kripke-semantics/and.md)
- [Disjunction of modal formulas](../../kripke-semantics/or.md)
- [The truth constant](../../kripke-semantics/top.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §3 (p. 146, definition of $\lambda^{\mathcal D}$), used with $\tau_2$ in §5.2 (p. 150).
