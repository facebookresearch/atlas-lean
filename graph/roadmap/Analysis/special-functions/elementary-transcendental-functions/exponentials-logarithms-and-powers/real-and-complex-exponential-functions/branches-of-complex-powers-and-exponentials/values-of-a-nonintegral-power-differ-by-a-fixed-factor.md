# Fixed factor between consecutive values of a nonintegral power

Let $z\in\mathbb C\setminus\{0\}$ and $b\in\mathbb C\setminus\mathbb Z$, with the integers embedded in $\mathbb C$. Write $\operatorname{Log}z=\ln|z|+i\operatorname{Arg}z$, where $\operatorname{Arg}z\in(-\pi,\pi]$ is the principal argument (equal to $\pi$ on the negative real axis). Index the values of the multivalued power $z^b$ by

$$
v_n=\exp\bigl(b(\operatorname{Log}z+2\pi i n)\bigr),\qquad n\in\mathbb Z.
$$

For each $n\in\mathbb Z$,

$$
v_{n+1}=\exp(2\pi i b)\,v_n,\qquad \exp(2\pi i b)\ne1,\qquad v_{n+1}\ne v_n.
$$

In particular, the multivalued power has at least two distinct values.

## Depends on

- [Values of a multivalued complex power](values-of-a-multivalued-complex-power.md)
- [Combining logarithmic magnitude and phase](../../the-principal-complex-logarithm/combining-logarithmic-magnitude-and-phase.md)

## Proof depends on

- [Addition law for the complex exponential](../addition-law-for-the-complex-exponential.md)
- [When the complex exponential equals one](when-the-complex-exponential-equals-one.md)
- [The complex exponential does not vanish](complex-exponential-does-not-vanish.md)

## Expansion

The prerequisites are listed above. A Lean proof of the stated fixed-factor result remains to be supplied.

## Sources

- Derived here from Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9): chapter 3, [“The Complex Power Function”](https://complex-analysis.com/content/power_function.html), for the integer-indexed values of $z^b$ and their multivaluedness when the exponent is not an integer, and chapter 2, [“The Logarithmic Function,” Example 2](https://complex-analysis.com/content/logarithmic_function.html#section1), for all logarithms of $1$. The fixed factor $\exp(2\pi i b)$ between consecutive values, and that it is not $1$ for $b\notin\mathbb Z$, are derived here from these.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, ed. 1.6, §3.4, Proposition 3.4.2(a), p. 48. (not read; unverified)
