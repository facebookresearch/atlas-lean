# Syntactic deterministic synthesis from least supports

Over an oligomorphic structure `M`
with quantifier-free orbit guards and the support intersection property, every equivariant data
language over `S × Atom` with `S` finite whose Myhill–Nerode quotient is orbit-finite is recognized
by a syntactic deterministic register automaton.

The automaton stores the least support of the current Nerode class in its registers; its control
state is an orbit representative together with the register allocation of that support. The rules
leaving a state are indexed by the orbits of `(support, input atom)`, guarded by their
quantifier-free definitions, and an input atom entering the least support is stored in a register
not used by the atoms kept from the previous support.
