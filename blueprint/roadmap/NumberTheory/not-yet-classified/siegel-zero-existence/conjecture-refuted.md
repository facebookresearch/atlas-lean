# Conjecture refuted

Claimed not to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. Every
quantifier case of both targets (all moduli, incl. D = 1, 2 edge cases and Lean division-by-zero
convention). This records external mathematics; no external Lean proof was replayed or imported
by this migration. This target is claimed refuted (unrefereed): Witness would give primitive χ ≠ 1, real β with 1/2 <
β < 1 and χ.LFunction β = 0. Theorem LFunction_ne_zero_of_half_lt_re : ∀ N [NeZero N] (χ :
DirichletCharacter ℂ N) s, 1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0 applies with Re β >
1/2 and χ ≠ 1: contradiction. Source: A. Sutherland (MIT), 'RH Lean proof: verification files'
(all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Lean FRO and Mathlib
Initiative, 'Lean verification of the Riemann Hypothesis' (21 Nov 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/; M. Rubinstein,
independent check of the Lean proof of RH and GRH for Dirichlet L-functions (21 Nov 2026),
https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/. Moved from
`OpenConjectures/NumberTheory/SiegelZeroExistence`.
