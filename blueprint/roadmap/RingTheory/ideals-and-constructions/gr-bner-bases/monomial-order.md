# Monomial order

Let $\sigma$ be a set of variables and identify the monomials in the variables $x_i$, $i \in \sigma$, with
the finitely supported exponent vectors $\sigma \to \mathbb N$. A *monomial order* on $\sigma$
is a linear order $\preceq$ on these exponent vectors that is a well-order and is compatible with
addition, meaning $a \preceq b$ implies $a + c \preceq b + c$, and that extends the
componentwise order: $a \le b$ coordinatewise implies $a \preceq b$. It is presented as an
additive, order-preserving bijection of $\sigma \to_0 \mathbb N$ onto a well-ordered,
linearly ordered cancellative commutative monoid.

## Remarks

- For a linearly ordered $\sigma$ whose reverse order is well-founded, the lexicographic order is a monomial order
  ([`MonomialOrder.lex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/MonomialOrder.lean#L203 "MonomialOrder.lex")).

## Sources

- B. Hassett, *Math 465 Lecture Notes*, spring 2002, Lecture 2 (16 January 2002), Section 2.2, Definition 2.2 and
  Remark 2.3, for monomial orders on $k[x_1, \ldots, x_n]$ (<https://www.math.brown.edu/bhassett/teaching/465spring02/465lec2.pdf>).
- H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004, Section 1.3, Definitions 1.3.2 and 1.3.4,
  pp. 3–4, for monomial orderings on $k[X_1, \ldots, X_n]$ (<https://sterk.win.tue.nl/algebra3/hoofd.pdf>).
- Both sources take finitely many variables and do not list the componentwise condition, which follows from the
  others: a well-order compatible with addition has $0$ as its least element.
