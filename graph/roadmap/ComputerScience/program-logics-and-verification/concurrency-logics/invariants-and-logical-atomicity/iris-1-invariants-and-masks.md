# Invariants and masks in Iris 1.0

For an Iris 1.0 assertion $P$ and an invariant name $\iota:\mathrm{Name}$, the assertion $\boxed{P}^{\iota}$ says that a shared invariant named $\iota$ governs resources for $P$. It records the existence of that invariant, not local ownership of its resources. The shared resources need only satisfy $\triangleright P$.

An *invariant mask* $E:\mathrm{InvMask}$ is a set of invariant names. When a mask annotates a Hoare triple or a view shift, its names designate the invariants enabled there. Write $\top$ for the set of all names, $-E$ for $\top\setminus E$, and $E\mathrel{\#}F$ for $E\cap F=\varnothing$ when $F$ is another mask. Both $\varnothing$ and $\top$ are masks.

## Depends on

- [Assertions in Iris 1.0](iris-1-assertions.md)

## Proof depends on

None.

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §4, p. 7, Figure 8 and the discussions of masks and later (invariant assertion and enabled names); §7.1, pp. 10-11, Figure 13 and its explanation (full mask, complement and disjointness).
