# Finite product evaluation of the gamma approximants

Let $n$ be a positive integer and $s\in\mathbb C$ with $\operatorname{Re}s>0$. Then

$$
\frac{n!\,n^s}{\prod_{j=0}^{n}(s+j)}
=\int_0^n \left(1-\frac{x}{n}\right)^n x^{s-1}\,dx.
$$

Powers of positive real bases use their real logarithms.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=45), MAT 205A, revision of May 14, 2020, §14, Lemma 7, printed pp. 42–43.
- The mathlib Community, [pinned declaration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean#L249 "Complex.GammaSeq_eq_approx_Gamma_integral").
