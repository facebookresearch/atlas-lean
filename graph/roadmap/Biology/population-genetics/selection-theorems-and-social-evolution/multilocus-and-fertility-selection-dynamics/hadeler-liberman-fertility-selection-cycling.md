# Hadeler–Liberman fertility-selection cycling theorem

This node covers the theorem of K. P. Hadeler and U. Liberman (1975) on single-locus diploid fertility selection. Unlike viability selection (where each genotype has a scalar fitness $w_{ij}$), fertility selection assigns a pair-specific fecundity $f_{ij,kl} \ge 0$ to each mating between genotypes $A_i A_j$ and $A_k A_l$, so the dynamics act directly on genotype frequencies rather than reducing to allele frequencies. Hadeler and Liberman (building on Bodmer 1965) showed that while *multiplicative* fertility matrices ($f_{ij,kl} = u_{ij} v_{kl}$) preserve Hardy–Weinberg structure and reduce to viability selection, general symmetric fertility matrices violate mean-fertility monotonicity, admit no global Lyapunov function, and support locally stable limit cycles and multiple stable polymorphisms even at a single biallelic locus.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the discrete-time single-locus biallelic diploid fertility-selection map on the genotype simplex $\Delta^2$ with mating fertility matrix $F$.
2. Reduction theorem for multiplicative fertilities (Bodmer–Penrose): reduction to allele frequencies and monotonic mean fertility.
3. Hadeler–Liberman's explicit symmetric fertility matrices producing non-monotonic mean fertility and persistent periodic orbits (via Hopf/Neimark–Sacker bifurcation on $\Delta^2$).

## Sources

- K. P. Hadeler and U. Liberman, "Selection models with fertility differences", *Journal of Mathematical Biology* 2 (1975), 19–32.
- W. F. Bodmer, "Differential fertility in population genetics models", *Genetics* 51 (1965), 411–424.
