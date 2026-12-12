# Linear fractional transformations as compositions of translations, dilations and inversion

Let $f(z) = (az + b)/(cz + d)$ be a linear fractional transformation, with $d \neq 0$ when $c = 0$; its domain is $\mathbb{C}$ if $c = 0$ and $\mathbb{C} \setminus \{-d/c\}$ if $c \neq 0$. On that domain:

- if $c = 0$, then $f(z) = \frac{a}{d}\, z + \frac{b}{d}$;
- if $c \neq 0$, then

    $$f(z) = \frac{bc - ad}{c^2} \cdot \frac{1}{z + \frac{d}{c}} + \frac{a}{c}.$$

Consequently every linear fractional transformation is a composition of translations $z \mapsto z + \beta$, dilations $z \mapsto \alpha z$ ($\alpha, \beta \in \mathbb{C}$) and the inversion $z \mapsto 1/z$.

## Depends on

- [Linear fractional and Möbius transformations](linear-fractional-transformation.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §3.1, Proposition 3.1.4, p. 39, for the two decomposition formulas for linear fractional transformations. The preceding paragraph introduces dilations among the Möbius maps; here scalar multiplication also includes the zero multiplier occurring in the displayed formulas for constant maps.
