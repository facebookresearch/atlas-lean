# Residues of the exponential divided by sine at zero and $\pi$

For $F(z)=\exp(z)/\sin(z)$, the residues at $0$ and at $\pi$ are

$$
\operatorname{Res}_{z=0}F=1,\qquad \operatorname{Res}_{z=\pi}F=-e^{\pi}.
$$

## Depends on

- [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"): the numerator.
- [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"): the denominator.
- [Residue of a function at a point](../../residue-theorem/residue.md): the residue at the indicated point.

## Proof depends on

- [Complex derivative of sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L44 "Complex.hasDerivAt_sin"): the derivative of the denominator at $0$ and $\pi$ is its cosine there.
- [Zeros of complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46 "Complex.sin_eq_zero_iff"): both centers are zeros of the denominator.
- [Cosine at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L317 "Complex.cos_zero") and [cosine at π](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1053 "Complex.cos_pi"): the two nonzero derivatives are $1$ and $-1$.
- [Exponential at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L97 "Complex.exp_zero"): the numerator at the first zero is one.

## Expansion

Attach the simple-zero quotient residue formula of Proposition 9.2.7 (§9.2, p. 146), applied in Example 9.2.8 with cosine values $1$ and $-1$ at the two centers.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§9.2, Examples 9.2.5 and 9.2.8, printed pp. 145–146](https://matthbeck.github.io/papers/complex.pdf#page=155).
- The same text, [§3.4, Definitions 3.4.1 and 3.4.4, pp. 47 and 49](https://matthbeck.github.io/papers/complex.pdf#page=57), defines the exponential and sine.
