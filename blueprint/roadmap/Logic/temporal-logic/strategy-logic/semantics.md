# Semantics

The semantics of strategy logic with imperfect information on `M` with strategy variables
`Var`: an evaluation relation `eval ρ χ φ`, for a track `ρ` of `M.game` from `s` to `t`, an
assignment `χ` of strategies at its last position `t` and a formula `φ`, and a model-checking
predicate on sentences, subject to the following defining equivalences. An atom holds when it
labels `t`; negation and disjunction are classical. `next φ` holds when `χ` assigns a strategy to
every agent of `M.game` (the extra agent included) and `φ` holds after one step of the outcome of
that profile, on the extended track under `χ` shifted along that step. `until φ ψ` holds when
`χ` assigns such a profile and, along its outcome, `ψ` holds after some number `i` of steps and
`φ` holds after every `j < i` steps, each time on the extended track under the shifted
assignment. `someStrategy x o φ` holds when, for some global strategy `σ` that is uniform for
`o`, `φ` holds on `ρ` once `x` is assigned `σ`'s strategy from `s` continued after `ρ`.
`bind a x φ` holds, when `a` is free in `φ` with its observations erased, exactly when `χ`
assigns a strategy to `x` and `φ` holds once `a` is assigned that strategy; when `a` is not free
there, it holds exactly when `φ` holds. On quantifier-free formulas, `χ` covering the free names
of the lifted formula (atoms and agents mapped by `some` into those of `M.game`, observations
erased) together with `eval ρ χ φ` is equivalent to strategy-logic satisfaction of the lifted
formula under `χ`. A sentence (a formula whose observation-erased form has no free names) passes
model checking exactly when, under the empty assignment completed by a constant strategy for the
extra agent, the free names of its lifted form are covered and it holds at the one-position
track at the initial position.
Assignments at the endpoint contain continuations of previously chosen strategies; the separate
track retains the full history needed when a new strategy is quantified.
