# A Möbius transformation is a bijection of the extended complex plane

Let $a, b, c, d \in \mathbb{C}$ with $ad - bc \neq 0$, and let $\hat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$ be the [extended complex plane](extended-complex-plane.md).

- If $c \neq 0$, define $f : \hat{\mathbb{C}} \to \hat{\mathbb{C}}$ by $f(z) = (az + b)/(cz + d)$ for $z \in \mathbb{C} \setminus \{-d/c\}$, $f(-d/c) = \infty$ and $f(\infty) = a/c$.
- If $c = 0$, define $f(z) = (az + b)/d$ for $z \in \mathbb{C}$ and $f(\infty) = \infty$.

In both cases $f$ is a bijection of $\hat{\mathbb{C}}$ onto itself. This extension of a [Möbius transformation](linear-fractional-transformation.md) to $\hat{\mathbb{C}}$ is again called a Möbius transformation.

## Depends on

- [Linear fractional and Möbius transformations](linear-fractional-transformation.md)
- [Extended complex plane](extended-complex-plane.md)

## Proof depends on

- [Inverse of a Möbius transformation](inverse-of-a-mobius-transformation.md)
- [Linear fractional transformations as compositions of translations, dilations and inversion](composition-of-translations-dilations-and-inversion.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Corollary 3.2.5 and the sentence after it (the case $c = 0$), §3.2, p. 42.
