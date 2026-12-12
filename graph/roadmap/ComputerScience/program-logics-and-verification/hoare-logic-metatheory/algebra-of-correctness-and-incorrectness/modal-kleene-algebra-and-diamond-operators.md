# Modal Kleene algebra and diamond operators

A *modal Kleene algebra* (MKA) is a Kleene algebra with tests $(K, B, +, ;, 0, 1, {}^*, \neg)$ equipped with algebraic domain and codomain (range) operators $d, r : K \to B$ that define forward and backward modal *diamond* and *box* predicate transformers.

The domain operator $d : K \to B$ satisfies $a \le d(a); a$, $d(p; a) \le p$, $d(a; d(b)) = d(a; b)$, $d(0) = 0$, and $d(a + b) = d(a) + d(b)$ for all $a, b \in K$ and tests $p \in B$; the codomain (range) operator $r : K \to B$ satisfies the dual axioms in the opposite algebra. From $d$ and $r$ one defines the backward and forward modal *diamond* operators on tests $p \in B$:

$$|a\rangle p = d(a; p) \qquad \text{and} \qquad \langle a| p = r(p; a),$$

representing respectively the exact set of states from which $a$ can reach $p$ (preimage) and the exact set of states reachable by $a$ from $p$ (strongest postcondition). Their De Morgan duals $|a] p = \neg |a\rangle (\neg p)$ and $[a| p = \neg \langle a| (\neg p)$ capture weakest liberal preconditions and strongest liberal postconditions inside pure equational algebra.

## Depends on

- [Verification inequality characterizes partial correctness](../../kleene-algebra-with-tests/test-mul-le-mul-test-iff.md)

## Proof depends on

None.

## Sources

- J. Desharnais, B. Möller and G. Struth, "Kleene Algebra with Domain", *ACM Transactions on Computational Logic* 7(4), 2006, pp. 798–833, [DOI 10.1145/1183278.1183285](https://doi.org/10.1145/1183278.1183285), Sections 3–5.
- J. Desharnais and G. Struth, "Internal Axioms for Domain Semirings", *Science of Computer Programming* 76(3), 2011, pp. 181–203, [DOI 10.1016/j.scico.2010.05.007](https://doi.org/10.1016/j.scico.2010.05.007), Sections 2–4.
