# Soundness of the LR(1) parser interpreter

This page concerns the pushdown interpreter driven by an LR(1) automaton that an untrusted generator produced. It asks what a successful run of the interpreter says about the input it consumed, whatever automaton drives it.

Fix a context-free grammar $G$ with start symbol $S$, whose productions carry semantic actions, and write $S \xrightarrow{v} w$ when $S$ derives the token word $w$ with semantic value $v$. Fix an LR(1) automaton for $G$, produced by an untrusted generator. Each state $\sigma$ carries its incoming symbol $\mathrm{incoming}(\sigma)$, the grammar symbol labelling the transitions that enter $\sigma$. The automaton drives a pushdown interpreter $\mathrm{parse}(\omega, n)$ on an input stream $\omega$ of tokens with fuel $n$, a natural number bounding the number of steps the interpreter may take. The interpreter returns a parse, a syntax error, fuel exhaustion, or an internal error when the stack does not have the expected shape. A parse consists of a semantic value $v$ and the remaining input $\omega'$, the part of $\omega$ that the interpreter did not consume.

**Theorem.** For every automaton, if $\mathrm{parse}(\omega, n)$ returns a parse with semantic value $v$ and remaining input $\omega'$, then $\omega = w\omega'$ for a word $w$ with $S \xrightarrow{v} w$.

The invariant is that the symbols of the states on the stack derive the consumed input.

## Sources

- J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", *ESOP 2012*, LNCS 7211, Springer, 2012, pp. 397–416, <https://xavierleroy.org/publi/validated-parser.pdf>: Section 3.1, Theorem 1.
