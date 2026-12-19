# Exchange law and the concurrent frame rule

In any concurrent Kleene algebra, encoding a Hoare triple $\{p\}\, a\, \{q\}$ by the inequality $p; a \le q$ makes both the concurrent separation-logic concurrency rule and the frame rule direct algebraic consequences of the exchange law.

Let $(K, +, ;, \parallel, 0, 1, {}^*, {}^{(\ast)})$ be a concurrent Kleene algebra and define the triple relation $\{p\}\, a\, \{q\} \iff p; a \le q$. Then:

1. **Concurrency rule**: if $\{p_1\}\, a_1\, \{q_1\}$ and $\{p_2\}\, a_2\, \{q_2\}$, then $\{p_1 \parallel p_2\}\, (a_1 \parallel a_2)\, \{q_1 \parallel q_2\}$, because

$$(p_1 \parallel p_2);(a_1 \parallel a_2) \le (p_1; a_1) \parallel (p_2; a_2) \le q_1 \parallel q_2.$$

2. **Frame rule**: setting $a_2 = 1$ and $p_2 = q_2 = r$ yields $\{p\}\, a\, \{q\} \implies \{p \parallel r\}\, a\, \{q \parallel r\}$.

Thus separating conjunction and parallel composition coincide algebraically as the commutative monoidal product $\parallel$, and the exchange law captures the essence of disjoint-concurrency framing in three lines of inequational reasoning.

## Depends on

- [Concurrent Kleene algebra](concurrent-kleene-algebra.md)
- [Soundness of concurrent separation logic](../../../program-logics-and-verification/concurrency-logics/soundness-of-concurrent-separation-logic.md)

## Proof depends on

- [Concurrent Kleene algebra](concurrent-kleene-algebra.md)
- [Soundness of concurrent separation logic](../../../program-logics-and-verification/concurrency-logics/soundness-of-concurrent-separation-logic.md)

## Sources

- C. A. R. Hoare, B. Möller, G. Struth and I. Wehrman, "Concurrent Kleene Algebra and its Foundations", *Journal of Logic and Algebraic Programming* 80(6), 2011, pp. 266–296, [DOI 10.1016/j.jlap.2011.04.005](https://doi.org/10.1016/j.jlap.2011.04.005), Section 4.
