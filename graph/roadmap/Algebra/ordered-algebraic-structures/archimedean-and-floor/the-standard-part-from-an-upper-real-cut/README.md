# The standard part from an upper real cut

Let $f:\mathbb R\to K$ be an order-preserving ring homomorphism into a linearly ordered field, and let $x\in K$. If $|x|$ is bounded by some natural number, its standard part is the unique real $s$ for which $x-f(s)$ is infinitesimal: $|x-f(s)|<f(\varepsilon)$ for every real $\varepsilon>0$. Otherwise its standard part is $0$. In either case the standard part equals the real infimum of $\{r\in\mathbb R:x<f(r)\}$, with infimum $0$ for an empty set or a set with no real lower bound.

## Idea

If $x$ is a positive infinitesimal, every positive real lies above it under $f$, but no negative real does. The cut therefore has infimum $0$: the cut detects the real boundary, not the infinitesimal difference.

## Statements

- [The standard part from an upper real cut](statement.md) — `ArchimedeanClass.stdPart_eq_sInf`.
