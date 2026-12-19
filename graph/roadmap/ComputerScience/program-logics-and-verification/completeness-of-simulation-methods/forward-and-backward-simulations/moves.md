# Moves of untimed automata

Let $s$ and $t$ be states of an untimed automaton $A$ and let $\beta$ be a finite word of external actions. A *move* $s \overset{\beta}{\Longrightarrow}_A t$ means there is a finite sequence of consecutive steps from $s$ to $t$ whose labels, after deleting all occurrences of the internal action $\tau$, form $\beta$. Such an execution fragment need not begin at a start state.

For a label $a$, write $\hat a$ for the empty word if $a=\tau$ and for the one-letter word $a$ otherwise. A move along the empty word allows any finite number of internal steps, including zero steps from a state to itself.

See [Untimed automata](untimed-automata.md) and [Moves and finite traces through single-sequence fragments](../move-and-finite-traces-iff-fragment.md).

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §2.1, pp. 6–7. Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
