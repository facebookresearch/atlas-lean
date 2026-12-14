# Complex tangent

For $z\in\mathbb C$ outside the zero set of cosine, tangent is defined by the quotient

$$
\tan z=\frac{\sin z}{\cos z}=-i\,\frac{\exp(2iz)-1}{\exp(2iz)+1}.
$$

## Depends on

- [Complex exponential in real coordinates](complex-exponential-in-real-coordinates.md)
- [Complex sine](complex-sine.md)
- [Complex cosine](complex-cosine.md)
- [Zeros of the complex cosine](zeros-of-the-complex-cosine.md)

## Proof depends on

- [Addition law for the complex exponential](addition-law-for-the-complex-exponential.md)
- [Reciprocal of the complex exponential](reciprocal-of-the-complex-exponential.md)
- [Value of the complex exponential at zero](value-of-the-complex-exponential-at-zero.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.4, Definition 3.4.4 and the following paragraph, p. 49.
- Robert Gardner, [*Complex Variables*, §3.34, “Trigonometric Functions”](https://faculty.etsu.edu/gardnerr/5337/notes/Chapter3-34.pdf#page=5), East Tennessee State University, revised 16 April 2024, p. 5, definition of tangent as sine divided by cosine and the following note on its singularities.
- Mathlib, [`Complex.cot_inv_eq_tan`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L427-L428) and [`Complex.cot_eq_exp_ratio`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L42-L53), for the exponential form: tangent is the inverse of the stated exponential quotient for cotangent, with $0^{-1}=0$ in Mathlib.
