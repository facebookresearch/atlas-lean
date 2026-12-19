# Finite bounds on exponentiated iterates

For any real starting value $x$ and natural $n$, put $x_0=x$ and
$x_{k+1}=x_k+1/(1+e^{x_k})$. Then $e^x+n/(1+e^{-x})\le e^{x_n}\le e^x+n$.
The lower slope is positive even when the starting point is negative.

## Sources

- Karlin and Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 5.2, pp. 112–113, specifies the map and asks about distances and fixed points. These finite orbit estimates are derived here.
