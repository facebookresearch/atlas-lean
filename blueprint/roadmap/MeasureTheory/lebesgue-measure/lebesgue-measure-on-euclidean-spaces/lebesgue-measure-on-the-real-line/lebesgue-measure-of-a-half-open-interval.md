# Lebesgue measure of a half-open interval

For all real numbers $a$ and $b$, the half-open interval $(a, b] = \{x \in \mathbb R : a < x \le b\}$ has Lebesgue measure $\max(b - a, 0)$, a value in $[0, \infty]$: the length $b - a$ when $a \le b$, and $0$ when $b < a$, in which case the interval is empty.

Here Lebesgue measure means the standard measure (`volume`) on the Borel σ-algebra of $\mathbb R$, the measure of the Stieltjes function $x \mapsto x$. Half-open intervals are Borel sets. The statement says nothing about sets that are not Borel, and on its own it does not identify this measure with the outer-measure construction on the definition page.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Real.volume_Ioc`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L110-L111, which states `volume (Ioc a b) = ENNReal.ofReal (b - a)` for all `a b : ℝ`; `ENNReal.ofReal` sends a negative real to $0$. The identification of `volume` with the Stieltjes measure of the identity is `Real.volume_eq_stieltjes_id` in the same file (L53-L71).
