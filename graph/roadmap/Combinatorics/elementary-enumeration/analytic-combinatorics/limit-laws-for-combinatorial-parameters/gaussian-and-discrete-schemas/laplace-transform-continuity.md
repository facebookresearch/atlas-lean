# Weak convergence from moment generating functions

Let $Y_n,Y$ be real random variables and write $M_n(s)=\mathbb E e^{sY_n}$ and $M(s)=\mathbb E e^{sY}$. Suppose every transform is finite on $[-a,a]$ for some $a>0$. If $M_n(s)\to M(s)$ for each real $s$ in this interval, then $Y_n$ tends in distribution to $Y$: the CDFs converge at every continuity point of the CDF of $Y$.

## Expansion

Missing: the common holomorphic strip and identification of the limit there for the Laplace-transform criterion (Theorem IX.4, p. 640).

## Depends on

- [Convergence in distribution through bounded continuous functions](../../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Vitali's convergence theorem](../../../../../Analysis/complex-analysis/cauchy-theory/sequences-and-normal-families/normal-families/vitali.md)
- [Lévy's continuity theorem](../../../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.4.2, Theorem IX.4, Laplace-transform part and proof reference, p. 640; definition of the transform, p. 639](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [Appendix C.5, convergence in law, p. 776](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [complexMGF and analyticOn_complexMGF](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/ComplexMGF.lean).
- Pinned Mathlib implementation inputs: [AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/IsolatedZeros.lean).
- Pinned Mathlib implementation inputs: [tendstoInDistribution_iff_tendsto_charFun](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/LevyConvergence.lean).
