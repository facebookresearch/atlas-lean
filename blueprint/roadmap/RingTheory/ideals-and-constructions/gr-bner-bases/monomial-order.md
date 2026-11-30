# Monomial order

Let $\sigma$ be a set of variables and identify the monomials of $k[x_i : i \in \sigma]$ with
the finitely supported exponent vectors $\sigma \to \mathbb N$. A *monomial order* on $\sigma$
is a linear order $\preceq$ on these exponent vectors that is a well-order and is compatible with
addition, meaning $a \preceq b$ implies $a + c \preceq b + c$, and that extends the
componentwise order: $a \le b$ coordinatewise implies $a \preceq b$. It is presented as an
additive, order-preserving bijection of $\sigma \to_0 \mathbb N$ onto a well-ordered,
linearly ordered cancellative commutative monoid.

The lexicographic order is a monomial order when the variables are well-ordered by the reverse of
their order, which holds whenever $\sigma$ is finite.

## Sources

- B. Hassett, *Math 465 Lecture Notes*, Brown University, 2002, Lecture 2, Definition 2.2 (https://www.math.brown.edu/bhassett/teaching/465spring02/).
