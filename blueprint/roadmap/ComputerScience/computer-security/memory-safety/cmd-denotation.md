# Denotational semantics of commands

The denotation `denot c s` of a
command `c` in a finite state `s` is a finite final state, `error`, or `none`
for nontermination, characterized by one equation per command. Finiteness
preservation holds by construction: `denot` takes `FinState` and `Outcome.ok`
carries `FinState`.
