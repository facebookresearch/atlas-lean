# Symmetric finite geometric sum

Let $N\ge0$ be an integer and $a\in\mathbb C$ with $a\ne0$ and $a\ne1$. Use integer powers, so $a^{-k}=1/a^k$ for positive integers $k$. Then

$$
\sum_{j=-N}^{N} a^j=\frac{a^{-N}-a^{N+1}}{1-a}.
$$

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md): integer powers and division in the complex field.

## Proof depends on

- [Multiplying a finite sum by a constant](../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): multiplication by $a$ shifts every exponent by one.

## Sources

- Juha Kinnunen, [*Partial Differential Equations*](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=33), Aalto University lecture notes, 2025, §2.8, geometric sum in the proof of Lemma 2.45, p. 30. The notes state the claim for $a\in\mathbb C\setminus\{1\}$; the page also assumes $a\ne0$, which the negative powers need.
