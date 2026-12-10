# Realtime private alternating finite automaton

A PAFA with `n` universal
states, `m` existential states and `k` input symbols: a universal transition relation
`stepU` sending a universal state, the current existential state and an input symbol or
end-marker to a set of pairs of a next universal state and a communication; an existential
relation `stepE` giving the legal existential successors of a handed-over existential
state; an initial universal state `startU`, an initial existential state `startE` and a set
`accept` of accepting universal states. A universal successor carrying `none` makes no
communication; `some e` hands state `e` to the existential player. The two end-markers are
`Sum.inr 0` and `Sum.inr 1`.
