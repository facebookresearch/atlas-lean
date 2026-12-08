# Max-product CKY parse score of a span

The max-product chart keeps one number per nonterminal and span: how much probability the best parse can carry. It uses a maximum where the inside algorithm uses a sum.

Fix a grammar $G$ with a finite terminal alphabet, a finite set of nonterminals with a distinguished start symbol, and a finite rule set in [Chomsky normal form](../../context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md) without an empty production. Its rules have the form $X\to a$ or $X\to YZ$. Give it [normalized rule probabilities](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/is-normalized.md) $q$ (nonnegative and summing to one for each left side). For nonempty input $x_1\dots x_n$, define $\pi(i,j,X)$ for $1\le i\le j\le n$ in order of increasing $j-i$.

For $i=j$, the score is the [leaf weight](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/leaf-weight.md): $q(X\to x_i)$ if that rule exists, and $0$ otherwise. For $i<j$ it is

$$
\pi(i,j,X)=\max_{(Y,Z),\,s} q(X\to YZ)\,\pi(i,s,Y)\,\pi(s+1,j,Z),
$$

where $(Y,Z)$ ranges over [binary rule bodies](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/bin-rules.md) with left side $X$ and $s$ over $i,\ldots,j-1$. An empty maximum is assigned $0$. Both child spans are strictly shorter. Tied products have the same score: no tie-breaking convention or backpointer is part of this definition.

## Expansion

Statement prerequisites:

- [Chomsky normal form](../../context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md).
- [Normalized PCFG](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/is-normalized.md).
- [Leaf weight in the inside recurrence](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/leaf-weight.md).
- [Binary rule bodies of a nonterminal](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/bin-rules.md).

Proof prerequisites:

None (definition).

## Sources

- Michael Collins, [*Probabilistic Context-Free Grammars*, §§1.1, 3.2 and 3.4.1–3.4.2](https://www.cs.columbia.edu/~mcollins/courses/nlp2011/notes/pcfgs.pdf): rule probabilities, the two permitted rule shapes, the empty-cell convention, the lexical base case, equation (1) and Figure 6.
