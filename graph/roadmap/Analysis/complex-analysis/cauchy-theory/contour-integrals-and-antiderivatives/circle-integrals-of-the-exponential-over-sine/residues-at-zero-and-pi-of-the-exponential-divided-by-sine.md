# Residues of the exponential divided by sine at zero and $\pi$

For $F(z)=\exp(z)/\sin(z)$, the residues at $0$ and at $\pi$ are

$$
\operatorname{Res}_{z=0}F=1,\qquad \operatorname{Res}_{z=\pi}F=-e^{\pi}.
$$

Here $\exp(w)=\sum_{k=0}^{\infty} w^k/k!$ and $\sin(w)=(\exp(iw)-\exp(-iw))/(2i)$.

## Depends on

- [Residue of a function at a point](../../isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md): the residue at the indicated point.

## Expansion

Attach the simple-zero quotient formula, the sine zeros and derivative, the cosine values $1,-1$ at $0,\pi$, and $\exp(0)=1$. Lebl’s Proposition 5.3.5 gives the quotient formula; a good expansion cites an independent source evaluating both residues of $\exp(z)/\sin(z)$.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.4, Definitions 3.4.1 and 3.4.4, pp. 47 and 49; §8.1, Example 8.1.3, p. 121; §9.2, Examples 9.2.5 and 9.2.8, pp. 145–146.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), version 1.10, §1.2.1, pp. 14–15 (exponential in polar form and sine in terms of exponentials); Proposition 2.4.6, pp. 48–49 (exponential series); Definition 5.3.1, p. 131 (residue); Proposition 5.3.5, p. 133 (residue of a quotient at a simple zero of its denominator).
- Pinned Mathlib references: [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"), [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"), [Complex derivative of sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L44 "Complex.hasDerivAt_sin"), [Zeros of complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46 "Complex.sin_eq_zero_iff"), [Cosine at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L317 "Complex.cos_zero"), [cosine at π](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1053 "Complex.cos_pi"), [Exponential at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L97 "Complex.exp_zero").
