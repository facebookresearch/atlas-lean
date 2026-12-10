# Safety of validated LR(1) automata

This page concerns the safety validator, a checker of decidable conditions on an LR(1) automaton produced by an untrusted generator. It asks what the validator's acceptance guarantees about the runs of the pushdown interpreter that the automaton drives.

Fix a context-free grammar $G$ with start symbol $S$, whose productions carry semantic actions. Fix an LR(1) automaton for $G$, produced by an untrusted generator, with initial state $\mathrm{init}$. Each state $\sigma$ carries its incoming symbol $\mathrm{incoming}(\sigma)$, the grammar symbol labelling the transitions that enter $\sigma$, and two annotations: $\mathrm{pastSymbols}(\sigma)$, a word of symbols, and $\mathrm{pastStates}(\sigma)$, a sequence of sets of states. These describe the part of the stack nearest the top. A reduction by a production $A \to \alpha$ pops $|\alpha|$ cells, where $|\alpha|$ is the length of the word $\alpha$. The goto table then gives, for the state $\sigma''$ uncovered on the stack and the nonterminal $A$, the state to push. An accepting state is a state in which the automaton may accept the input. The automaton drives a pushdown interpreter $\mathrm{parse}(\omega, n)$ on an input stream $\omega$ of tokens with fuel $n$, a natural number bounding the number of steps the interpreter may take. The interpreter returns a parse, a syntax error, fuel exhaustion, or an internal error when the stack does not have the expected shape.

The safety validator checks the following decidable conditions, where $\{\sigma\}$ is the set whose only element is $\sigma$:

- for every transition from $\sigma$ to $\sigma'$, $\mathrm{pastSymbols}(\sigma')$ is a suffix of $\mathrm{pastSymbols}(\sigma)\,\mathrm{incoming}(\sigma)$ and $\mathrm{pastStates}(\sigma')$ is a suffix of $\mathrm{pastStates}(\sigma)\{\sigma\}$;
- for every reduction by $A \to \alpha$ in state $\sigma$, $\alpha$ is a suffix of $\mathrm{pastSymbols}(\sigma)\,\mathrm{incoming}(\sigma)$, and the goto table is defined on $A$ at every state that can lie $|\alpha|$ cells down the stack;
- every accepting state differs from the initial state, has incoming symbol $S$, and has $\{\mathrm{init}\}$ as its past states.

**Theorem.** Suppose the safety validator accepts the automaton. Then $\mathrm{parse}(\omega, n)$ is never an internal error, for every input stream $\omega$ and every fuel $n$.

The safety conditions ignore lookahead: an LR(1) automaton is safe exactly when its underlying nondeterministic LR(0) automaton is. So the validator does not depend on how the automaton was constructed.

## Sources

- J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", *ESOP 2012*, LNCS 7211, Springer, 2012, pp. 397–416, <https://xavierleroy.org/publi/validated-parser.pdf>: Section 3.2, Theorem 2.
