# Exists gin sum universal bounded multiset

If `X` is countable then some idealized update function `f : X → ℝ` makes,
for every irrational `ε` (`Irrational ε`), the GIN update
`(c, M) ↦ (1 + ε) * f c + (M.map f).sum` injective on `{p | p.2.card < N}`,
and every `g : X → Multiset X → β` with `β` nonempty factor as
`g c M = φ ((1 + ε) * f c + (M.map f).sum)` there. The GIN form of Xu, Hu,
Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019.
