# Reducing non-negative coefficient synthesis to integer coefficient synthesis

Consider an acyclic threshold-automaton sketch with unique initial location $a$, a distinct target $c$, and a finite set $S$ of coefficient indeterminates. The sketch has finitely many locations, shared natural-number counters, and rules. Each rule moves one process along a directed edge when a process is at its source and its guard holds, and adds zero or one to each counter. A guard is a conjunction of comparisons between a positive integer multiple of a counter and an affine integer expression in the natural-number parameters, each comparison being one of $<$, $\le$, $=$, $\ge$, $>$. Coefficient entries may be placeholders from $S$; an assignment substitutes one integer at every occurrence of each placeholder and must preserve the positivity of counter multipliers. The rule graph has no directed cycle. Initially, all processes are at the initial location and all counters are zero. The environment specifies the allowed parameter valuations and the population at each valuation; assume some allowed valuation supplies at least one process. A target is uncoverable if no finite run from any initial configuration puts a process there.

Keep the environment and the old rules, and introduce a fresh initial location $b$ in place of $a$ and a fresh counter $q$ that no rule increments. Add an unguarded rule $b\to a$ and, for every $s\in S$, a rule $b\to c$ guarded by $q>s$. None of the added rules changes any counter. The new sketch is acyclic. There exists a non-negative assignment making $c$ uncoverable in the original sketch if and only if there exists an integer assignment making $c$ uncoverable in the new sketch.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. R. Balasubramanian, "Coefficient Synthesis for Threshold Automata", ATVA (2022), doi:10.1007/978-3-031-19135-0_9; extended version arXiv:2304.08917v3, Section 3.3, proof of Theorem 3.1, pp. 13–14.
