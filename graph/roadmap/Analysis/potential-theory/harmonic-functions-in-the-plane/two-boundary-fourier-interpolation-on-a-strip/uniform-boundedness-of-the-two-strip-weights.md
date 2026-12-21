# Uniform boundedness of the two strip weights

Let $b>0$ be the width of a horizontal strip and let $k=|\xi|$ for a nonzero real frequency $\xi$. For $0\le y\le b$ the weights of the lower and upper Dirichlet data are, respectively,

$$
L(k,y)=\frac{\sinh(k(b-y))}{\sinh(kb)},\qquad
R(k,y)=\frac{\sinh(ky)}{\sinh(kb)}.
$$

For fixed $b$, both weights are bounded uniformly over all $k>0$ and $y\in[0,b]$. The frequency zero is excluded.

## Depends on

- [Dirichlet traces on a horizontal strip](dirichlet-traces-on-a-horizontal-strip.md)
- [Two-trace Fourier formula for the strip](two-trace-fourier-formula-for-the-strip.md): the two multipliers of the transformed traces.
- [Complex hyperbolic sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md): restricted to real arguments.

## Proof depends on

- Order and sign of the real hyperbolic sine: `Real.sinh_le_sinh`, `Real.sinh_nonneg_iff` and `Real.sinh_pos_iff` for the numerators and the common denominator.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=212), University of Toronto APM346, 7 June 2021 snapshot (preface, p. v; PDF © 2026), §5.3.5, p. 202, (5.3.26)–(5.3.28) for the strip and its data, (5.3.31) and the following sentence for the two weights and their boundedness.
- Mathlib, [order comparison](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L401-L402), [nonnegativity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L422) and [positivity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L413) of the real hyperbolic sine.
