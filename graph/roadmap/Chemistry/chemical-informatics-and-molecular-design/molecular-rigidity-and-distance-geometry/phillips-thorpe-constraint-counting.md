# Phillips-Thorpe Mean-Field Rigidity Threshold

Counting bond-stretching and bond-bending constraints in a three-dimensional covalent network gives at least $6-\tfrac52\langle r\rangle$ floppy modes per atom, with equality exactly when the constraints are independent, so the mean-field rigidity threshold is $\langle r\rangle=2.4$.

Let $G=(V,E)$ be a finite simple graph with $N=|V|$ atoms, every atom $i$ having coordination $r_i=\deg(i)\ge 2$, and mean coordination $\langle r\rangle=\frac1N\sum_i r_i=2|E|/N$. Let $p:V\to\mathbb{R}^3$ be a configuration. The bond-stretching constraints fix $\|p(i)-p(j)\|$ for $ij\in E$; there are $N\langle r\rangle/2$ of them. At each atom $i$ with neighbors $j_1,\dots,j_{r_i}$ the bond-bending constraints fix the $2r_i-3$ second-neighbor distances $\|p(j_1)-p(j_2)\|$ and $\|p(j_1)-p(j_s)\|$, $\|p(j_2)-p(j_s)\|$ for $3\le s\le r_i$. Let $N_c$ be the total number of constraints, counted with multiplicity, and $J(p)$ the $N_c\times 3N$ Jacobian of the corresponding squared-distance functions. The number of floppy modes is $F=\dim\ker J(p)$.

**Theorem.** The constraint count is

$$
N_c=\sum_{i\in V}\Bigl(\frac{r_i}{2}+2r_i-3\Bigr)=N\Bigl(\frac52\langle r\rangle-3\Bigr),
$$

and the floppy modes satisfy

$$
\frac{F}{N}\ge 6-\frac52\langle r\rangle ,
$$

with equality if and only if the rows of $J(p)$ are linearly independent. In particular $F>0$ whenever $\langle r\rangle<2.4$, and if $p(V)$ affinely spans $\mathbb{R}^3$ the number of nontrivial floppy modes $F-6$ is at least $N(6-\frac52\langle r\rangle)-6$. In the mean-field approximation, which assumes all constraints independent, the number of floppy modes per atom is $f=6-\frac52\langle r\rangle$ for $\langle r\rangle\le 2.4$, vanishing at the rigidity threshold $\langle r\rangle=2.4$.

## Context

Phillips's constraint counting and Thorpe's floppy-mode analysis explain why covalent glasses such as germanium-selenium alloys change behavior near mean coordination $2.4$, which for $\mathrm{Ge}_x\mathrm{Se}_{1-x}$ occurs at $x=0.2$. The count is the starting point for rigidity percolation in network glasses.

## Depends on

None.

## Proof depends on

- [Maxwell-Calladine Index Theorem for Frameworks](maxwell-calladine-index-theorem.md)

## Expansion

Each bond is shared by two atoms, giving $r_i/2$ stretching constraints per atom, and $r_i$ unit bond directions at an atom carry $2r_i$ angular freedoms of which $3$ are a rigid rotation, giving $2r_i-3$ angular constraints, which the listed second-neighbor distances realize; summing and using $\sum_i r_i=N\langle r\rangle$ gives $N_c$. The constraints are squared distances, so $J(p)$ is twice the rigidity matrix of a bar framework on $V$ with bars for bonds and second neighbors, and rank-nullity gives $F=3N-\operatorname{rank}J(p)\ge 3N-N_c$, with equality exactly when there is no self-stress; this is the Maxwell-Calladine identity with $m=F-6$. Dividing by $N$ yields the bound. Needed sub-lemmas: the per-atom angular count, the identification of bond-bending constraints with second-neighbor bars, and rank-nullity with multiplicities of repeated rows.

## Sources

- [M. F. Thorpe, Continuous deformations in random networks, Journal of Non-Crystalline Solids 57 (1983) 355-370](https://doi.org/10.1016/0022-3093%2883%2990424-6)
- [J. C. Phillips, Topology of covalent non-crystalline solids I, Journal of Non-Crystalline Solids 34 (1979) 153-181](https://doi.org/10.1016/0022-3093%2879%2990033-4)
