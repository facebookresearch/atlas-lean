# Exists gin vec sum universal bounded multiset

If `X` is countable and `n ≠ 0` (`[NeZero n]`) then some idealized update
function `f : X → Fin n → ℝ` makes, for every irrational `ε`, the vector GIN
update `(c, M) ↦ (1 + ε) • f c + (M.map f).sum` injective on
`{p | p.2.card < N}`, and every `g : X → Multiset X → β` with `β` nonempty
factor as `g c M = φ ((1 + ε) • f c + (M.map f).sum)` there. The vector GIN form
of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*,
ICLR 2019.
