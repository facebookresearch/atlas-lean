# Entire extension of the exponential divided difference

Beck, Marchesi, Pixton and Sabalka give the following extension of the exponential divided difference. For $z\in\mathbb C\setminus\{0\}$ set $h(z)=(e^z-1)/z$. They show that the singularity at zero is removable and that the power series

$$
H(z)=\sum_{n=0}^{\infty}\frac{z^n}{(n+1)!}
$$

converges for every $z\in\mathbb C$ and defines an entire function with $H(z)=h(z)$ for every $z\ne0$.

## Depends on

- [Isolated singularity, removable singularity, pole and essential singularity](../isolated-singularity-and-its-types.md)
- [Entire functions](../../../../entire-functions/growth-of-entire-functions-along-continua/entire.md)

## Proof depends on

- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Value of the complex exponential at zero](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [The divided differences of a holomorphic function are holomorphic](../differentiable-on-iterate-dslope.md)
- [Uniform tails of factorial series after an index shift](uniform-tails-of-factorial-series-after-an-index-shift.md)
- Multiplication by a fixed complex number commutes with limits of convergent series. Removing the initial term subtracts it from the sum.

## Expansion

Check the coefficient shift against the source. Take $m=1$ in the uniform estimate on each closed disc. Multiply the sum by $z$ before shifting the index to obtain $e^z-1$. At zero compare the constant term directly with the derivative of the exponential rather than dividing by $z$.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §9.1, Example 9.1.2, p. 139 (not read; unverified): the extension, its coefficients and convergence on the whole plane. See also §8.1, Example 8.1.3, p. 121 (not read; unverified), for the exponential series.
