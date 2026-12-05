# Prime Number Theorem Error Term holds

Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target is claimed to hold (unrefereed): Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. Under RH, |π(x) − li(x)| < √x·log x/(8π) for x ≥ 2657 (Schoenfeld
1976, Cor. 1; von Koch 1901). The offset Li differs from li by a constant. √x·log x =
O(x·exp(−√(log x/C8))) because (1/2)·log x dominates √(log x/0.7551) + log log x. Source: A.
Sutherland (MIT), 'RH Lean proof: verification files' (all checks finished, page updated
2026-11-25); five verified theorem statements quoted verbatim, over Mathlib definitions,
https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) −
li(x)| < √x log x/(8π), x ≥ 2657, under RH), https://arxiv.org/abs/2109.02249; Wikipedia,
Riemann hypothesis: first nontrivial zeros at imaginary parts ±14.135; von Koch's RH error
bound, https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
