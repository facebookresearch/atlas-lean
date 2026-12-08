# Semantics

For an atom type `A`, a semantics supplies three predicates with these laws. At global time
`i` on an occurrence-indexed team with a stuttering clock `τ`, a positive (respectively negative)
literal holds iff its atom is present (respectively absent) on every occurrence at its local
position `τ i t`. Conjunction requires both operands; Boolean disjunction requires either on
the same team. Split disjunction requires a partition of the occurrences into a subset and its
complement, each satisfying its operand with the restricted clock. Next evaluates at `i+1`.
Until requires the right operand at some `k ≥ i` and the left throughout `[i,k)`; weak until also
allows the left operand to hold forever from `i`. Existential and universal quantification
evaluate the operand at `i` under some, respectively every, strict clock agreeing with `τ` on
every occurrence through `i`. Existential team satisfaction holds iff the formula holds at zero
for some initial strict clock. Model checking a formula well formed for the chosen logic on a
finite rooted serial Kripke structure holds iff its team, with one labelled trace per infinite
path from the root, existentially satisfies that formula.
