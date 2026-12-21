# Cosine of a multiple angle via Chebyshev polynomials

Let $T_n$ denote the real Chebyshev polynomial of the first kind, with $T_0=1$ and $T_1=X$, the indeterminate. For negative indices the recurrence runs backwards, so $T_{-m}=T_m$ for positive integers $m$. For every real angle $\theta$ and integer $n$, evaluating at $\cos\theta$ gives $T_n(\cos\theta)=\cos(n\theta)$.

Source: Mathlib, [`Polynomial.Chebyshev.T_real_cos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Basic.lean#L149 "Polynomial.Chebyshev.T_real_cos").
