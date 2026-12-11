# Residues of the exponential divided by sine at zero and $\pi$

For $F(z)=\exp(z)/\sin(z)$, the residues at $0$ and at $\pi$ are

$$
\operatorname{Res}_{z=0}F=1,\qquad \operatorname{Res}_{z=\pi}F=-e^{\pi}.
$$

Here $\exp(w)=\sum_{k=0}^{\infty} w^k/k!$ and $\sin(w)=(\exp(iw)-\exp(-iw))/(2i)$.

## Depends on

- [Residue of a function at a point](../../residue-theorem/residue.md): the residue at the indicated point.

## Expansion

Attach the simple-zero quotient formula, the sine zeros and derivative, the cosine values $1,-1$ at $0,\pi$, and $\exp(0)=1$ used in §9.2, Examples 9.2.5 and 9.2.8 (pp. 145–146).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§9.2, Examples 9.2.5 and 9.2.8, printed pp. 145–146](https://matthbeck.github.io/papers/complex.pdf#page=155).
- The same text defines the complex exponential in polar coordinates in [§3.4, Definition 3.4.1, p. 47](https://matthbeck.github.io/papers/complex.pdf#page=57), proves its power-series formula for every complex argument in [§8.1, Example 8.1.3, p. 121](https://matthbeck.github.io/papers/complex.pdf#page=131), and defines sine in terms of the exponential in [§3.4, Definition 3.4.4, p. 49](https://matthbeck.github.io/papers/complex.pdf#page=59).
- Pinned Mathlib references: [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"), [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"), [Complex derivative of sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L44 "Complex.hasDerivAt_sin"), [Zeros of complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46 "Complex.sin_eq_zero_iff"), [Cosine at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L317 "Complex.cos_zero"), [cosine at π](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1053 "Complex.cos_pi"), [Exponential at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L97 "Complex.exp_zero").
