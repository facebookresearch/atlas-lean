# Rall's equivalent-cylinder theorem for passive dendritic trees

Consider a passive dendritic tree whose branches obey the linear cable equation, with electrotonic length $L = \ell/\lambda$ for a branch of physical length $\ell$ and space constant $\lambda$, and with the same membrane and axial resistivities $R_M$, $R_A$ in all branches. Rall's conditions (Rall 1959, 1962) for collapsing a parent branch $0$ and two daughters $1$, $2$ into a single cylinder are: (1) all terminal ends have the same boundary condition, for example sealed; (2) the daughters have the same electrotonic length; and (3) the diameters satisfy the 3/2-power rule $d_0^{3/2} = d_1^{3/2} + d_2^{3/2}$, which expresses that the input conductance of the parent matches the sum of those of the daughters, so that there is no impedance mismatch at the branch point. Under these conditions, with input applied at the trunk, the three branches can be replaced by a single cylinder with the diameter of the parent and electrotonic length equal to the sum of the electrotonic lengths of the parent and a daughter; applying this at every branch point collapses a whole tree whose terminals end at a common electrotonic distance into one cylinder (Rall 1962, 1964).

## Depends on

- [Passive cable equation on a dendritic tree](passive-cable-tree.md)
- [Input conductance of a passive branch](branch-input-conductance.md)
- [The three-halves matching condition at a bifurcation](three-halves-matching.md)

## Proof depends on

- [Input relation for a sealed finite cable](../../nernst-potential-and-the-steady-state-cable-equa/sealed-end-input.md)
- [Voltage symmetry at equal electrotonic distances](electrotonic-voltage-symmetry.md) for an initially resting tree with sealed tips.

## Expansion

The following steps still need sources and links:

1. Specify which conductances are compared at the fork and justify the matching calculation, distinguishing a semi-infinite branch from a finite branch with a load at its far end.
2. Show how the junction conditions reduce to those for an unbranched cylinder. Cover the terminal conditions and inputs for which the argument works, and the passage from one fork to a whole tree.
3. Give separate steady and transient statements, including the initial data needed in the transient case. For each hypothesis, seek a sourced example of what can fail without it.

## Sources

- Original result: W. Rall, Theory of physiological properties of dendrites, Ann. N.Y. Acad. Sci. 96 (1962), 1071–1092. <https://doi.org/10.1111/j.1749-6632.1962.tb54120.x>
- W. Rall, Branching dendritic trees and motoneuron membrane resistivity, Exp. Neurol. 1 (1959), 491–527.
- W. Rall, Theoretical significance of dendritic trees for neuronal input-output relations, in R. F. Reiss (ed.), Neural Theory and Modeling, Stanford University Press, 1964, 73–97.
