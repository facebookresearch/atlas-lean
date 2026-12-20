# Policy iteration for template polyhedra and complexity barriers

A template fixes the linear forms whose bounds describe a set of program states. For a guarded affine assignment, the source and target locations may use different templates. For bounds with nonempty concretization, closure selects a minimum over finitely many vertices in each row whose multiplier constraints are feasible.

The fixed-point questions concern systems of bounds for programs with affine assignments, linear guards and joins. The complexity question concerns strategy improvement in parity games.

## Expansion

1. Specify the policy equations for the template operations and the hypotheses under which evaluating a policy gives sound bounds.
2. State for which rational and integer systems of min/max affine equations max-strategy iteration computes the least solution, including the optimization problems and feasibility certificates.
3. Identify the anti-cycling rules and termination guarantees for zero-weight cycles or degenerate linear programs.
4. Determine the iteration lower bound for all-switches Vöge–Jurdziński strategy improvement on binary-counter parity games, specifying the family and initial strategy.

## Depends on

- [Template polyhedra and their concretization](template-polyhedra.md)
- [Template abstraction by nonnegative multipliers](template-abstraction.md)
- [Template postcondition of a guarded affine assignment](guarded-affine-template-postcondition.md)
- [Min-strategy representation and policy iteration for abstract fixed points](min-strategy-and-policy-iteration.md)

## Proof depends on

- [Optimality of template abstraction](template-abstraction-optimality.md)
- [Vertex policies for template closure](template-closure-policies.md)
- [Soundness, termination, and exactness of policy iteration](soundness-and-exactness-of-policy-iteration.md)

## Sources

- S. Sankaranarayanan, H. B. Sipma, and Z. Manna, [*Scalable Analysis of Linear Systems using Mathematical Programming*](https://theory.stanford.edu/~srirams/papers/vmcai05.pdf), VMCAI 2005, §3.1, Definitions 5–8 and Lemma 1, and §3.2, Definition 11 and the computation before Example 8 (authors' PDF, pp. 6–9 and 11–12).
- S. Gaubert, E. Goubault, A. Taly, and S. Zennou, "Static analysis by policy iteration on relational domains", *ESOP 2007*, LNCS 4421, Springer, 2007, pp. 237–252, <https://doi.org/10.1007/978-3-540-71316-6_17>, §§2.2 and 3.2 ([authors' PDF](https://www.lix.polytechnique.fr/Labo/Sarah.Zennou/Papers/Esop07.pdf), pp. 5–6 and 12).
- T. Gawlitza and H. Seidl, "Solving systems of rational equations through strategy iteration", *ACM Transactions on Programming Languages and Systems* 33(3):11, 2011, <https://doi.org/10.1145/1961204.1961207> (not read; unverified).
- O. Friedmann, "An exponential lower bound for the parity game strategy improvement algorithm as we know it", *Proceedings of the 24th Annual IEEE Symposium on Logic in Computer Science (LICS 2009)*, 2009, pp. 145–156, <https://doi.org/10.1109/LICS.2009.27> (not read; unverified).
