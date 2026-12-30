# The interpretation of a parsing expression grammar is a function

Let $G$ be a [parsing expression grammar](parsing-expression-grammars.md) with finite terminal alphabet $V_T$ and finite nonterminal alphabet $V_N$. Terminal and nonterminal symbols are distinguished by their tags, and either alphabet may be empty.

For any parsing expression $e$ and input word $x \in V_T^*$, write $(e, x) \Rightarrow (n, o)$ when $e$ on $x$ has a derivation in $G$ with step count $n \in \mathbb{N}$ and outcome $o$. The outcome is either the word consumed on success or the failure symbol $f$. Write $\varepsilon$ for the empty word and $e^*$ for repetition of $e$.

1. If $(e, x) \Rightarrow (n, y)$ with $y \in V_T^*$, then $y$ is a prefix of $x$.
2. If $(e, x) \Rightarrow (n_1, o_1)$ and $(e, x) \Rightarrow (n_2, o_2)$, then $n_1 = n_2$ and $o_1 = o_2$: the relation is a partial function.
3. ($*$-loop condition.) If $(e, x) \Rightarrow (n_1, \varepsilon)$, then $e^*$ does not handle $x$: there are no $n_2, o_2$ with $(e^*, x) \Rightarrow (n_2, o_2)$.

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>, Section 3.3: the three theorems following the definition of the relation $\Rightarrow_G$ (outputs are prefixes of the input, $\Rightarrow_G$ is a function, and the $*$-loop condition) (not read; unverified).
