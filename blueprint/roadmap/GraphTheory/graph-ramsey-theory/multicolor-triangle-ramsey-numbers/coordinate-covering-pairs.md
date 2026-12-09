# Coordinate-covering pairs

This definition is stated as defined in OpenAI's ten-proofs formal development at revision 94bc0feb, which is unrefereed. For natural numbers $H,s$, write $X=[H]^s$ for the words of length $s$ over the alphabet $[H]=\{0,\ldots,H-1\}$. Two maps $f,g:X\to X$ are **coordinate-covering** if for every ordered pair $x,y\in X$,

$$
\bigl(\exists i\in[s],\ x_i=f(y)_i\bigr)\quad\text{or}\quad
\bigl(\exists i\in[s],\ y_i=g(x)_i\bigr).
$$

Here $[s]=\{0,\ldots,s-1\}$. The alternatives are inclusive. The first map guesses a coordinate of $x$ from $y$; the second guesses a coordinate of $y$ from $x$. Neither map sees the word it is trying to guess.

## Sources

- [Claimed statement: `IsCoordinateCovering`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L820-L824)
