# Feinberg theorem: the deficiency one algorithm decides capacity for multiple positive steady states in regular deficiency-one networks

For regular deficiency-one mass-action networks, the capacity for multiple positive steady states is decided by a finite family of linear sign-compatibility systems built from the reaction graph, the deficiency one algorithm.

Let a mass-action reaction network have deficiency $\delta=c-\ell-s=1$ (with $c$ complexes, $\ell$ linkage classes and $s=\dim\mathcal S$), and be regular in the source's sense: every linkage class has exactly one terminal strong linkage class, the network's confluence vector satisfies the source's support conditions, and its reaction graph has the required shelf structure. Say the network has the capacity for multiple steady states if for some positive rate constants a stoichiometric compatibility class contains two distinct positive steady states.

**Theorem (Feinberg, 1988).** Under the hypotheses above, the network has the capacity for multiple positive steady states if and only if at least one of a finite set of systems of linear equalities and strict inequalities in an unknown vector $\mu\in\mathbb R^n$, constructed from cuts and shelves of the reaction graph, has a solution:

$$
\text{capacity for multistationarity}\iff\exists\,\text{admissible cut and shelving with a solvable sign-compatibility system}.
$$

Each system is a linear feasibility problem, so the criterion is decidable; for steady states $c^{**}\ne c^*$ in one class, $\mu=\log(c^{**}/c^*)$ must be sign-compatible with $\mathcal S$ and satisfy the inequalities, and conversely any solution yields rate constants with two steady states.

## Depends on

None.

## Proof depends on

- [The linkage-class deficiencies sum to at most the deficiency](../../../../Chemistry/chemical-kinetics/deficiency-one-theory-of-reaction-networks/sum-linkage-class-deficiency-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Deficiency, regular deficiency-one networks, confluence vectors and the shelving of the reaction graph.
2. Reduction of steady-state equations to sign conditions on $\mu=\log(c^{**}/c^*)$.
3. Construction of the finite family of inequality systems from cuts and shelves.
4. Equivalence theorem: multiple steady states exist if and only if some system is feasible.

## Sources

- [M. Feinberg, *Chemical reaction network structure and the stability of complex isothermal reactors - II. Multiple steady states for networks of deficiency one*, Chemical Engineering Science 43(1) (1988), 1-25.](https://doi.org/10.1016/0009-2509(88)87122-7)
