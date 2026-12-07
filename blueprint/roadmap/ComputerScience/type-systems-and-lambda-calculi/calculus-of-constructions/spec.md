# Specifications of pure type systems

A specification over a type $C$ of constants consists
of a set of sorts $\mathcal S \subseteq C$, a set of axioms $c : s$ with $c \in C$ and
$s \in \mathcal S$, and a set of rules $(s_1, s_2, s_3)$ of sorts (Barendregt, *Lambda calculi
with types*, Definition 5.2.1). Here the sorts are a predicate `IsSort`, the axioms a relation
`Axiom c s` and the rules a relation `Rule s₁ s₂ s₃`, together with proofs that the type of every
axiom and every member of every rule is a sort. The subject of an axiom may be any constant, as
in the system $\lambda\tau$ with its axiom $0 : *$ (Example 5.2.4(5)).
