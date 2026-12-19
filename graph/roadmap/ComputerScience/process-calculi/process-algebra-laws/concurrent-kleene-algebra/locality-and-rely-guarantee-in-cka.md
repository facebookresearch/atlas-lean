# Locality and rely-guarantee in concurrent Kleene algebra

Within a concurrent Kleene algebra, rely-guarantee quintuples for interfering shared-memory concurrency are encoded algebraically via invariant elements, and the Jones rely-guarantee parallel composition rule follows purely from the exchange law and Kleene star induction.

Define an element $r \in K$ to be an *invariant* if $1 \le r$, $r; r \le r$, and $r \parallel r \le r$ (equivalently $r = r^* = r^{(\ast)}$). Encode a rely-guarantee specification $\{p, r\}\, a\, \{g, q\}$ by the pair of inequalities

$$p; (a \parallel r) \le q \qquad \text{and} \qquad a \le g,$$

asserting that running $a$ in parallel with environment interference bounded by $r$ from precondition $p$ achieves $q$, while $a$ itself respects guarantee $g$. If $r_1, r_2, g_1, g_2$ are invariants satisfying the mutual compatibility conditions $g_1 \le r_2$ and $g_2 \le r_1$, then from $\{p_1, r_1\}\, a_1\, \{g_1, q_1\}$ and $\{p_2, r_2\}\, a_2\, \{g_2, q_2\}$ the CKA axioms derive

$$\{p_1 \parallel p_2,\, r_1 \sqcap r_2\}\, (a_1 \parallel a_2)\, \{g_1 \parallel g_2,\, q_1 \parallel q_2\},$$

unifying disjoint concurrent separation logic and interfering rely-guarantee reasoning inside one algebraic calculus.

## Depends on

- [Concurrent Kleene algebra](concurrent-kleene-algebra.md)
- [Exchange law and the concurrent frame rule](exchange-law-and-concurrent-frame-rule.md)

## Proof depends on

- [Concurrent Kleene algebra](concurrent-kleene-algebra.md)
- [Exchange law and the concurrent frame rule](exchange-law-and-concurrent-frame-rule.md)

## Sources

- C. A. R. Hoare, B. Möller, G. Struth and I. Wehrman, "Concurrent Kleene Algebra and its Foundations", *Journal of Logic and Algebraic Programming* 80(6), 2011, pp. 266–296, [DOI 10.1016/j.jlap.2011.04.005](https://doi.org/10.1016/j.jlap.2011.04.005), Section 5.
