# Rule

A Datalog rule `R(u₀) ← R₁(u₁), …, Rₙ(uₙ)`: the head relation `rel` (here `R`) and a
conjunctive query with constants `query`, whose head tuple is the argument tuple `u₀` of the
head atom and whose body atoms are the body atoms of the rule. Terms are variables and
constants; there are no function symbols. This is raw syntax: arities are not enforced (one
relation name may occur with tuples of different lengths, as in `H(x) ← E(x), E(x, x)`), and
safety is the separate predicate `Rule.Safe`.
