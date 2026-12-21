# Logarithmic derivative of a product

Let $f,g:\mathbb C\to\mathbb C$ and $z\in\mathbb C$, with $f(z)\neq0$ and
$g(z)\neq0$, and let $f$ and $g$ be complex differentiable at $z$. Then the
logarithmic derivative of the product $fg$ at $z$ is the sum of those of $f$
and $g$:

$$
\frac{(fg)'(z)}{f(z)g(z)}=\frac{f'(z)}{f(z)}+\frac{g'(z)}{g(z)}.
$$

## Remarks

Mathlib proves `logDeriv_mul` for functions $\mathbb K\to\mathbb K'$ between
nontrivially normed fields, with $\mathbb K'$ a normed $\mathbb K$-algebra; this
page states the case $\mathbb K=\mathbb K'=\mathbb C$.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, ed. 1.6 (August 2025), §9.3, p. 147, immediately before (9.1); §2.2, Proposition 2.2.5(b), p. 27.
- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=34), 14 May 2020, §10, Definition 13 and Lemma 5, pp. 31–32 (the finite-product identity, here with two nonvanishing factors). Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=31), v1.10, §2.2, Proposition 2.2.4(ii), p. 31, for the product rule.
