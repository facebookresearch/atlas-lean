# The logarithmic derivative of a split polynomial

Let $K$ be a field and let $F\in K[X]$ split into linear factors over $K$.
List its roots as $z_1,\ldots,z_d$, repeating each according to its multiplicity.
For every $z\in K$ with $F(z)\ne 0$, the formal derivative $F'$ satisfies

$$
\frac{F'(z)}{F(z)}=\sum_{j=1}^d\frac{1}{z-z_j}.
$$

A nonzero constant gives an empty sum, equal to zero. For the zero polynomial no point
satisfies the nonvanishing hypothesis. In particular the formula applies to every complex
polynomial at each point where it is nonzero.

## Sources

- Mathlib, `Polynomial.Splits.eval_derivative_div_eval_of_ne_zero` in `Mathlib.Algebra.Polynomial.Splits`, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- [The fundamental theorem of algebra](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), for splitting over the complex numbers.
