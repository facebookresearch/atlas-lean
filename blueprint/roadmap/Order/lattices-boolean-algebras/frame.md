# Frame

A **frame** on a type $\alpha$ is a compatible complete lattice and Heyting algebra
structure. In particular it supplies a Heyting implication and pseudocomplement satisfying

$$
c\le(a\Rightarrow b)\quad\Longleftrightarrow\quad c\wedge a\le b,
\qquad a^\complement=a\Rightarrow\bot.
$$

Finite meets distribute over arbitrary joins:
$a\wedge\bigvee S=\bigvee_{b\in S}(a\wedge b)$.
The class carries the implication and pseudocomplement operations as well as the complete
lattice operations; it is not merely a predicate on a bare lattice. Neither Boolean
complementation nor complete distributivity of arbitrary meets over arbitrary joins is
asserted.

## Sources

- Mathlib, [`Order.Frame`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/CompleteBooleanAlgebra.lean#L76 "Order.Frame"),
  `Mathlib.Order.CompleteBooleanAlgebra`.
