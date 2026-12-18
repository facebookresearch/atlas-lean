# Parameters of the immunotherapy model

For cancer cells: natural birth and death rates
`b(p)`, `d(p)`; competition kernels `c(p, p̃)` (raising the death rate) and `c_b(p, p̃)`
(lowering the birth rate); the therapy kernel `t(z, p)` and the numbers `ℓ^kill_w(z, p)` of
cytokines released per killing; natural and cytokine-induced switch kernels `s^g(p, p̃)` and
`s^g_w(p, p̃)`; mutation probabilities `μ_g` and the mutant-type kernel `m((g, p), (g̃, p̃))`.
For T cells: natural birth and death rates `b(z)`, `d(z)`, the stimulated reproduction kernel
`b(z, p)` and the numbers `ℓ^prod_w(z, p)` of cytokines released per stimulated reproduction.
For cytokines: decay rates `d(w)`.

Sign conditions: `d`, `c`, `t`, `s^g`, `s^g_w`, `m`, `b(z)`, `d(z)`, `b(z, p)` and `d(w)` are
nonnegative and `0 ≤ μ_g ≤ 1`; `b(p)` and `c_b(p, p̃)` may be any reals. The source takes every
real parameter in `ℝ₊` and `m((g, p), ·)` a probability law with `m((g, p), (g, p)) = 0`; those
conditions are not imposed here.

## Sources

- Baar et al. (2016), Section 2.1 (numbering of the preprint arXiv:1505.00452v3).
