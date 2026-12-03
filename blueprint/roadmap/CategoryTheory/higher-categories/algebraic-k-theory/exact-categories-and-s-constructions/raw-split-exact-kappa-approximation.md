# Raw split-exact sequences admit sufficiently large kappa approximation

The infinity-category of raw split-exact sequences of small stable infinity-categories,
with maps commuting with the specified right adjoints, is accessible. For some
uncountable regular $\kappa$, every raw split-exact sequence is a $\kappa$-filtered
colimit of $\kappa$-compact raw split-exact sequences. Choose the working $\kappa$ large
enough for this and for the completed analogue.

## Proof sketch

Proposition 5.26 identifies raw split-exact data with raw localizations. Use the same
accessible pullback of cartesian/cocartesian fibrations with fully faithful right
adjoints as in Proposition 5.27, now with the accessible inclusion Cat_ex→Cat_infty
rather than Cat_perf→Cat_infty. Finite limits commute with filtered colimits in
Cat_infty, so the resulting localization category is accessible.

## Depends on

- [Split-exact sequences of raw stable infinity-categories](../noncommutative-motives/additive-motives/raw-split-exact-sequence.md)
- [Small stable categories form compactly generated infinity-categories](../stable-categorical-k-theory/categorical-k-invariants/small-stable-category-compact-generation.md)

## Proof depends on

- [Accessible reflective localization](../../../accessible-and-presentable-categories/infinity-categories/localizations-and-adjoints/accessible-reflective-localization.md)

## Sources

- A. Blumberg, D. Gepner and G. Tabuada, A universal characterization of higher algebraic K-theory, Geometry & Topology 17 (2013), 733–838, DOI 10.2140/gt.2013.17.733 — [checked edition](https://msp.org/gt/2013/17-2/gt-v17-n2-p03-s.pdf), Proposition 5.26 on both raw and completed domains; accessibility proof of Proposition 5.27 using Proposition 4.25; Notation 8.2.
