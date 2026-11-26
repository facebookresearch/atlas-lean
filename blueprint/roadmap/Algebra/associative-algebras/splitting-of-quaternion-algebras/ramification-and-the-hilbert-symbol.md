# Ramification of $H_{a,b}$ at a prime is detected by the Hilbert symbol

Let $a, b \in \mathbb{Q}^\times$ and let $p$ be a prime. Then $p$ ramifies in the quaternion algebra
$H_{a,b}$ if and only if the $p$-adic Hilbert symbol $(a, b)_p$ of the images of $a$ and $b$ in
$\mathbb{Q}_p$ equals $-1$, that is, if and only if $a x^2 + b y^2 = 1$ has no solution
$x, y \in \mathbb{Q}_p$.

If $(a, b)_p = 1$, the ternary form $z^2 - a x^2 - b y^2$ is isotropic over $\mathbb{Q}_p$, by the
local criterion for ternary forms with $(a_1, a_2, a_3) = (1, -a, -b)$, for which
$(-a_1 a_2, -a_1 a_3)_p = (a, b)_p$. The norm form $x_0^2 - a x_1^2 - b x_2^2 + ab x_3^2$ of
$H_{a,b} \otimes \mathbb{Q}_p$ is then isotropic, and the algebra splits, so $p \notin \Delta_{a,b}$.
The same criterion and reduction give the converse once the norm form of a split algebra is known to
be isotropic.

## Expansion

A good expansion has a page for the remaining direction, that if
$H_{a,b} \otimes \mathbb{Q}_p \cong M_2(\mathbb{Q}_p)$ then the norm form
$x_0^2 - a x_1^2 - b x_2^2 + ab x_3^2$ has a nontrivial zero over $\mathbb{Q}_p$, stated precisely
with its locator in a source it cites.

## Depends on

- [The ramified primes of the quaternion algebra $H_{a,b}$](quaternion-algebra-ramified-primes.md)
- [The $p$-adic Hilbert symbol](../../../NumberTheory/p-adic-numbers/hilbert-symbol/padic-hilbert-symbol.md)

## Proof depends on

- [Representation by ternary quadratic forms over $\mathbb{Q}_p$ and $\mathbb{R}$](../../../NumberTheory/quadratic-forms-sums-of-squares/ternary-form-local-representation.md), part 1, for the isotropy of $z^2 - a x^2 - b y^2$ exactly when $(a, b)_p = 1$
- [Anisotropy of the quaternion norm form reduces to a ternary form](forall-quaternary-norm-form-eq-zero-iff.md), to pass between the norm form and $z^2 - a x^2 - b y^2$
- [Quaternion algebras with isotropic norm form split](nonempty-alg-equiv-matrix-of-norm-form-e.md), for the splitting when $(a, b)_p = 1$

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, preprint arXiv:math/0703907v1 (2007), proof of Lemma 4.2, p. 4: "For given a, b, p the
  ramification may be tested by computing a Hilbert symbol as in [Ser73, p. 20, Theorem 1], for
  example."
