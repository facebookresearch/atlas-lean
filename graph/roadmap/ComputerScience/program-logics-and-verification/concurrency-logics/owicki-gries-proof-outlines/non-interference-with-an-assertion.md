# Non-interference with an assertion

A command does not interfere with `p` if each of
its atomic actions `(r, a)` preserves `p` on steps from `r`, i.e. the partial-correctness
triple $\{p \cap r\}\,a\,\{p\}$ is valid. A basic update `f` steps from `s` to `f s`; an
`await` body can step to any result of the supplied terminating-execution relation `exec`.
If no such result exists from an enabled state, the triple has no obligation at that state.
See Prensa Nieto, *Hoare Logic for Parallel Programs*, §§1.3–1.4, `com_validity` and
`interfree_aux`.
