# Residues of the exponential over sine at zero and $\pi$

Let $F(z)=\exp(z)/\sin(z)$ for complex $z$ with $\sin(z)\ne0$. Use the conventions

$$
\exp(w)=\sum_{k=0}^{\infty}\frac{w^k}{k!},\qquad
\sin(w)=\frac{\exp(iw)-\exp(-iw)}{2i},
$$

where $w\in\mathbb C$ and $i$ is the imaginary unit. The residues of $F$ at the two points are

$$
\operatorname{Res}_{z=0} F=1,\qquad
\operatorname{Res}_{z=\pi} F=-e^{\pi}.
$$

## Depends on

- [Residue of a function at a point](../../isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)
- [Complex sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md)

## Proof depends on

- [Simple zeros of complex sine at zero and $\pi$](simple-zeros-of-sine-at-zero-and-pi.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Complex cosine at zero](complex-cosine-at-zero.md)
- [Complex cosine at $\pi$](complex-cosine-at-pi.md)
- [Residue of $f/g$ at a simple zero of $g$](../../isolated-singularities-laurent-series-and-residues/residues/residue-of-a-quotient-at-a-simple-zero.md)
- [Complex derivative of sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Value of the complex exponential at zero](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §3.4, Definitions 3.4.1 and 3.4.4, pp. 47 and 49 (functions), Propositions 3.4.2 and 3.4.5, pp. 48–50 (derivatives); §8.1, Example 8.1.3, p. 121 (exponential series); §9.2, Definition 9.2.1, p. 144 (residue), Example 9.2.5, p. 145, and Proposition 9.2.7 and Example 9.2.8, p. 146 (both values, by limits and by the quotient formula).
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), version 1.10 (5 November 2026), §1.2.1, pp. 14–15 (polar exponential and sine), Proposition 2.4.6, pp. 48–49 (exponential series), Definition 5.3.1 and the following integral formula, p. 131 (residue and normalized circle integral), Proposition 5.3.5, p. 133 (general quotient rule).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L54-L63), [complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L26-L29), [derivative of sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L44-L45), [zeros of sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46), [cosine at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L317), [cosine at $\pi$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1053) and [exponential at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L97). These are inputs, not evaluations of the residues.
