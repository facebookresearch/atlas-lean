# The partial derivative automaton

Let $r$ be a regular expression over an alphabet
$\alpha$ with decidable equality, and let $M$ be the nondeterministic automaton whose states are
the regular expressions over $\alpha$, with the single start state $r$, a transition from $s$ to
$t$ on a letter $a$ whenever $t \in \mathrm{pder}_a s$, and accepting states the $s$ with
$\mathrm{matchEpsilon}(s)$. Then $M$ accepts exactly the language $L(r)$ of $r$, and only
finitely many states are reachable from $r$. The deterministic automaton that the subset
construction gives from $M$, whose states are the sets of regular expressions over $\alpha$,
also accepts exactly $L(r)$, and only finitely many of its states are reachable from its start
state $\{r\}$.

## Sources

- T. Nipkow and D. Traytel, "Unified decision procedures for regular expression equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558, Springer, 2014, Section 4 (partial derivatives as a nondeterministic automaton, or a deterministic one after the subset construction) and Section 4.2 (the interpretation P), crediting V. Antimirov, "Partial derivatives of regular expressions and finite automaton constructions", Theoretical Computer Science 155 (1996).
