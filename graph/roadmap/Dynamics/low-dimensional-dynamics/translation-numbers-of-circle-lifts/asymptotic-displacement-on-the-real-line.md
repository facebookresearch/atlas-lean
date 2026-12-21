# Asymptotic displacement on the real line

Write the circle as $\mathbb R/\mathbb Z$. Let $f:\mathbb R\to\mathbb R$ be a nondecreasing lift that commutes with integer translation: $f(x+1)=f(x)+1$. For a natural number $k$, write $f^k$ for $k$-fold composition. Mathlib defines the translation number by applying its limit operator `limUnder` at infinity to the real sequence $n\mapsto f^{2^n}(0)/2^n$. The numerator is the displacement from the starting point $0$; the denominator is the number of iterations.

Source: Mathlib, [`CircleDeg1Lift.translationNumber`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Circle/RotationNumber/TranslationNumber.lean#L550 "CircleDeg1Lift.translationNumber").
