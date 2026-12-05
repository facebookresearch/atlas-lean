# Non-speculative evaluation

**Non-speculative evaluation** `σ —o→ σ'`: executes `p(a(pc))`; `none`
marks a silent step. `skip` and `spbarr` advance `pc` silently. For a
destination `x ≠ pc` (no step otherwise): `x ← e` sets `x` to `⟦e⟧(a)`;
`x ←[e'?] e` sets `x` to `⟦e⟧(a)` if `⟦e'⟧(a) = 0` and leaves it unchanged
otherwise; `load x, e` sets `x` to `m(n)` for `n = ⟦e⟧(a)` and emits
`load n`; each advances `pc`, and only the load emits an observation.
`store x, e` writes `a(x)` at `n = ⟦e⟧(a)`, advances `pc` and emits
`store n`. `beqz x, ℓ` jumps to `ℓ` emitting `pc ℓ` if `a(x) = 0`, else
advances `pc` emitting `pc (a(pc) + 1)`. `jmp e` jumps to `⟦e⟧(a)` emitting
`pc`. If `p(a(pc)) = ⊥` the step sets `pc` to `⊥` silently. Each target is
pinned by equations on memory and registers, so a rule applies exactly when
its update keeps `⊥` out of registers other than `pc` (source, Figure 5 and
Appendix A, Figure 9).
