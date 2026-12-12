# Concurrent Kleene algebra

A *concurrent Kleene algebra* (CKA) is a structure $(K, +, ;, \parallel, 0, 1, {}^*, {}^{(\ast)})$ in which $(K, +, ;, 0, 1, {}^*)$ is a Kleene algebra for sequential composition, $(K, +, \parallel, 0, 1, {}^{(\ast)})$ is a commutative Kleene algebra for concurrent composition, and the two operations satisfy the *exchange law*.

With the natural order $a \le b \iff a + b = b$, the two Kleene algebras share the same join $+$, annihilator $0$ (infeasible/aborting behavior), and unit $1$ (inert/skip action), and interact via the *interchange (exchange) law*:

$$(a \parallel b);(c \parallel d) \le (a; c) \parallel (b; d)$$

for all $a, b, c, d \in K$. Setting $b = 1$ or $c = 1$ yields the *small exchange laws* $a; (c \parallel d) \le (a; c) \parallel d$, $(a \parallel b); d \le a \parallel (b; d)$, and $a; b \le a \parallel b$, expressing that every sequential execution is a special case of concurrent interleaving. Both sequential and concurrent Kleene stars satisfy the standard unfold and induction axioms.

## Depends on

- [Verification inequality characterizes partial correctness](../../../program-logics-and-verification/kleene-algebra-with-tests/test-mul-le-mul-test-iff.md)

## Proof depends on

None.

## Sources

- C. A. R. Hoare, B. Möller, G. Struth and I. Wehrman, "Concurrent Kleene Algebra and its Foundations", *Journal of Logic and Algebraic Programming* 80(6), 2011, pp. 266–296, [DOI 10.1016/j.jlap.2011.04.005](https://doi.org/10.1016/j.jlap.2011.04.005), Sections 2 and 3.
