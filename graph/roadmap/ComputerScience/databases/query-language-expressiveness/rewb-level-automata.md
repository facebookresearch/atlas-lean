# Automaton runs for regular expressions with binding

Let $s$ be a regular expression with binding in $F_i$ ($i\geq 0$) or $E_i$ ($i\geq 1$). Appendix A.1 of Praveen and Srivathsan assumes that distinct binding occurrences use distinct variable names. Let $\nu$ assign a data value to each free variable of $s$. The appendix defines a run of the level automaton $A(s)$ as follows:

- In $F_0$, a transition reads one letter with its datum, testing its guard, if present, against $\nu$.
- In $F_i$ for $i>0$, a transition labeled by an $E_i$ subexpression $t$ reads any word in $L(t,\nu|_{\mathrm{fv}(t)})$. The valuation does not change.
- In $E_i$, the control is acyclic. A transition labeled $a{\downarrow}_x$ reads $(a,d)$ and sets $x$ to $d$. A transition labeled by an $F_{i-1}$ subexpression $t$ reads a word in its language under the current valuation restricted to the free variables of $t$, without changing that valuation.

A run starts in an initial state with valuation $\nu$, and the words read on its successive transitions concatenate to the input. It accepts if the last state is accepting. The set of words with an accepting run is denoted by $L(A(s),\nu)$.

## Remarks

The source's claims beyond the statement above. Praveen and Srivathsan write: “For every expression $f_i^1$, and for every valuation $\nu$ of $\mathrm{fv}(f_i^1)$, the languages $L(f_i^1,\nu)$ and $L(A(f_i^1),\nu)$ are equal. Similarly for expressions $e_i^1$.” ([Full version](https://arxiv.org/abs/1603.00658v2), Appendix A.1, Lemma A.1, p. 14.)

## Expansion

Split the finite control at each level from the rules that update valuations on transitions, then define acceptance for a run reading an entire data word.

## Depends on

- [Regular expressions with binding, free variables, valuations and levels](regular-expressions-with-binding-and-levels.md)

## Proof depends on

None for the definition of a run.

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, §3, p. 117:5 (automaton view and acyclicity). The [full version](https://arxiv.org/abs/1603.00658v2), Appendix A.1, pp. 13–14, defines runs and acceptance for both classes.
