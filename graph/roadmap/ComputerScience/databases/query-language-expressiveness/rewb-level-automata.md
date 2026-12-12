# Automaton runs for regular expressions with binding

Let $s$ be a regular expression with binding in $F_i$ ($i\geq 0$) or $E_i$ ($i\geq 1$), with different variable names at different binding occurrences. Let $\nu$ assign a data value to each free variable of $s$. Praveen and Srivathsan's automaton $A(s)$ reads the outer expression as finite control over the following transition labels:

- In $F_0$, a transition reads one letter with its datum, testing its guard, if present, against $\nu$.
- In $F_i$ for $i>0$, a transition labeled by an $E_i$ subexpression $t$ reads any word in $L(t,\nu|_{\mathrm{fv}(t)})$. The valuation does not change.
- In $E_i$, the control is acyclic. A transition labeled $a{\downarrow}_x$ reads $(a,d)$ and sets $x$ to $d$. A transition labeled by an $F_{i-1}$ subexpression $t$ reads a word in its language under the current valuation restricted to the free variables of $t$, without changing that valuation.

A run starts in an initial state with valuation $\nu$, and the words read on its successive transitions concatenate to the input. **Lemma A.1.** The words for which such a run ends in an accepting state are exactly those in $L(s,\nu)$.

## Expansion

The automaton uses different transition alphabets at successive levels. Separate its finite control from the run relation that interprets a label under a valuation. Appendix A.1 states language agreement and indicates induction on the level; it does not spell out that induction.

## Depends on

- [Regular expressions with binding, free variables, valuations and levels](regular-expressions-with-binding-and-levels.md)

## Proof depends on

- [The finite-automaton and regular-expression descriptions of regular languages](../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, §3, p. 117:5 (automaton view and acyclicity). The [full version](https://arxiv.org/abs/1603.00658v2), Appendix A.1, pp. 13–14, defines the runs and states Lemma A.1 for both classes.
