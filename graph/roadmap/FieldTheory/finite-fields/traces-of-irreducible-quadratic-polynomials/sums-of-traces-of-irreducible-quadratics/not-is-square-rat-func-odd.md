# The radicands of the function field of $X$ are not squares, for $q$ odd

Let $K$ be a
field of characteristic different from $2$ and let $c, a \in K$ with $c \ne 0$ and $a \ne 0$. In
the rational function field $K(x)$, none of

$$c(x^2 - 1), \qquad c\bigl((a/2 - x)^2 - 1\bigr),
\qquad c(x^2 - 1) \cdot c\bigl((a/2 - x)^2 - 1\bigr)$$

is a square. These are the conditions under which, by Kummer theory, adjoining square roots of
the first two gives an extension of $K(x)$ of degree $4$ (for $K = \mathbb{F}_q$ and for
$K = \overline{\mathbb{F}}_q$); this lemma states only the three non-square facts.

The proof: a polynomial that is a square in $K(x)$ is a square in $K[x]$, and each of the three
polynomials has a simple root: $1$, $a/2 - 1$, and $-1$ (or $1$ if $a = -4$).

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "Eliminating $x_2$ shows that the projective closure $\overline{X}$ of $X$ is a geometrically integral intersection of two quadrics in $\mathbb{P}^3$, with function field $\mathbb{F}_q(x_1)(\sqrt{c(1 - x_1^2)}, \sqrt{c(1 - (a/2 - x_1)^2)})$". From $x_1^2 - cy_1^2 = 1$ the radicands are $c(x_1^2 - 1)$ and $c((a/2 - x_1)^2 - 1)$, as here; the two forms differ by a square root of $-1$.
