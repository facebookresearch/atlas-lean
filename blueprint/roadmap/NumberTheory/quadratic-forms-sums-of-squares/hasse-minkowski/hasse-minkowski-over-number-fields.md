# Hasse–Minkowski theorem over number fields

Let $K$ be a number field, and for each place $v$ of $K$, finite or infinite, let $K_v$ be the completion of $K$ at $v$. Let $f$ and $g$ be quadratic forms in $n \ge 1$ variables with coefficients in $K$.

1. **Zeros.** The form $f$ has a nonzero zero in $K^n$ if and only if it has a nonzero zero in $K_v^n$ for every place $v$.
2. **Representations.** If $f$ is nondegenerate and $c \in K$ is not zero, the equation $f(x) = c$ has a solution in $K^n$ if and only if it has a solution in $K_v^n$ for every place $v$.
3. **Equivalence.** If $f$ and $g$ are nondegenerate, they are equivalent over $K$, that is, $g(x) = f(Ax)$ for an invertible matrix $A$ with entries in $K$, if and only if they are equivalent over $K_v$ for every place $v$.

For $K = \mathbb{Q}$ the places are the primes and $\infty$, the completions are the fields $\mathbb{Q}_p$ and $\mathbb{R}$, and the first two statements are the [theorem for zeros](hasse-minkowski-for-zero.md) and the [theorem for representations](hasse-minkowski-for-representations.md) over $\mathbb{Q}$.

## Depends on

- [Places of a number field](../../algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/place.md)

## Expansion

This page is still to be broken down. A good expansion has a definition page for the completion of a number field at a place, states the three parts on pages of their own, and gives the proof the same shape as over $\mathbb{Q}$: reduction to diagonal forms, the cases of two, three and four variables, where the product formula for the Hilbert symbol over $K$ and the existence of elements with prescribed local behaviour are used, and an induction from five variables on.

## Sources

- H. Hasse, *Darstellbarkeit von Zahlen durch quadratische Formen in einem beliebigen algebraischen Zahlkörper*, J. Reine Angew. Math. 153 (1924), 113–130, for zeros and representations.
- H. Hasse, *Äquivalenz quadratischer Formen in einem beliebigen algebraischen Zahlkörper*, J. Reine Angew. Math. 153 (1924), 158–162, for equivalence.
- O. T. O'Meara, *Hilbert's eleventh problem: The arithmetic theory of quadratic forms*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 379–400.
