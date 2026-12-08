# The Lindelöf hypothesis, as a statement

The statement that for every `ε > 0`,
`‖riemannZeta (1 / 2 + Complex.I * t)‖ = o(t ^ ε)` as `t → +∞`, with `Real.rpow t ε` (the Lindelöf
hypothesis `conjecture`).

The Lindelöf hypothesis, that $\zeta(1/2+it) = O(t^{\varepsilon})$ as $t \to \infty$ for every
$\varepsilon > 0$, is posed in E. Lindelöf, Quelques remarques sur la croissance de la fonction
$\zeta(s)$, Bull. Sci. Math. 32 (1908), 341–356.

As of 7 December 2026, this statement is not proved here, and it is solved in the following form
only: for every `ε > 0` there are `C` and `t₀` with `‖ζ(σ + it)‖ ≤ C |t| ^ ε` for all
`1 / 2 ≤ σ ≤ 1` and `|t| ≥ t₀`. That form follows from Mathlib's `RiemannHypothesis`, which has a
Lean proof outside this library (the theorem `riemannHypothesis` of Levent Alpöge's Lean library of
20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here), by Lemma 8 of
Venkatasubbareddy and Sankaranarayanan (2024), proved in this library under that hypothesis as
`MetaMathlibExt.zeta_le_rpow_of_riemannHypothesis` (Lean 4, Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`, `Classical.choice`,
`Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

**The source's claims beyond the statement above.** Harper (2020, §2; quoted from the seminar text,
Séminaire Bourbaki no 1159 (March 2019), p. 8) writes: "the classical Lindelöf Hypothesis (the truth
of which follows from the Riemann Hypothesis) conjectures that …" (formula elided), where the
bound is $|\zeta(1/2+it)| \ll_\varepsilon t^\varepsilon$ for every $\varepsilon > 0$ and all
large $t$.

## Sources

- A. J. Harper, The Riemann zeta function in short intervals [after Najnudel, and Arguin, Belius, Bourgade, Radziwiłł and Soundararajan], Séminaire Bourbaki, exposé 1161, Astérisque 422 (2020), 391–414, https://doi.org/10.24033/ast.1140 (quoted from the seminar text, no 1159, March 2019, https://www.bourbaki.fr/TEXTES/Exp1159-Harper.pdf); Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md; L. Alpöge, Lean library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis at commit 40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026), Source archive row; Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the Distribution of the Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24 (2024), Article A110, Lemma 8; E. Lindelöf, Quelques remarques sur la croissance de la fonction ζ(s), Bull. Sci. Math. 32 (1908), 341–356.
