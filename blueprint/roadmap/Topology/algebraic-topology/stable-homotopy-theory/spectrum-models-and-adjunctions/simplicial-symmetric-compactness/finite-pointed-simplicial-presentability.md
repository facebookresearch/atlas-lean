# Finite pointed simplicial sets are finitely presentable

If a pointed simplicial set K has finitely many nondegenerate simplices, Hom_*(K,−) preserves ordinary filtered colimits. For every m≥0 the same holds for K∧Δ[m]_+. Hence the simplicial mapping object Map_*(K,−) preserves filtered colimits degreewise.

## Proof sketch

A finite simplicial set is finitely presentable by the finite-presheaf
criterion. In pointed simplicial sets the set of based maps is the fiber
over the chosen basepoint of the map that evaluates at the basepoint of the
source. Forgetting the basepoint preserves filtered colimits, and filtered
colimits of sets commute with finite limits, so the fiber also commutes
with filtered colimits. The product $K\times\Delta[m]_+$ is finite, and the
smash $K\wedge\Delta[m]_+$ is its quotient collapsing the wedge; a quotient
of a finite simplicial set is finite. Apply the pointed result to this smash
in each mapping-object degree.

## Depends on

- [Pointed simplicial sets](../../../../not-yet-classified/basic/pointed-sset.md)

## Expansion

Construct finite simplex presentations, including for finite smash products.

## Sources

- Denis-Charles Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge University Press (2019), [corrected author edition, July 30, 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Corollary 1.3.12, p. 13, and the proof of Corollary 3.9.8, pp. 134–135, for the finite pointed mapping object and arbitrary filtered colimits.
- Jacob Lurie, *Kerodon*, [§3.6.1](https://kerodon.net/tag/0130), Propositions 3.6.1.7 and 3.6.1.9, Remark 3.6.1.6, and Corollary 3.6.1.10, for finite simplicial sets, products, quotients, and the degreewise mapping-object argument.
