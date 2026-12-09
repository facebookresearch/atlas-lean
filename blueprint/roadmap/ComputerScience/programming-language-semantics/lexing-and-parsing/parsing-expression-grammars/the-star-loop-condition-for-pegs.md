# The star-loop condition for PEGs

This page concerns the repetition operator $*$ of a parsing expression grammar. It asks what happens when an expression is repeated on an input string at which that expression succeeds without consuming anything.

Let $G$ be a [parsing expression grammar](parsing-expression-grammars.md) with interpretation $\Rightarrow$ (written $\Rightarrow_G$ in the source). Here $V_T$ is the finite set of terminal symbols of $G$, and $V_T^*$ is the set of finite strings over $V_T$. The interpretation $\Rightarrow$ relates a pair $(e, x)$, where $e$ is a parsing expression of $G$ and $x \in V_T^*$ is an input string, to pairs $(n, o)$. In such a pair, $n \geq 0$ is a step count and $o$ is an outcome: either a string in $V_T^*$, which indicates success, or a distinguished symbol $f \notin V_T$, which indicates failure. One writes $(e, x) \Rightarrow (n, o)$ when the two pairs are related. Below, $n_1, n_2$ are step counts, $o_2$ is an outcome, $\varepsilon$ is the empty string, and $e^*$ is the zero-or-more repetition of the expression $e$. An expression $e$ handles $x$ when $(e, x) \Rightarrow (n, o)$ for some $n$ and $o$.

**Theorem.** ($*$-loop condition.) If $(e, x) \Rightarrow (n_1, \varepsilon)$, then $e^*$ does not handle $x$: there are no $n_2, o_2$ with $(e^*, x) \Rightarrow (n_2, o_2)$.

The result is proved by induction on step counts.

## Depends on

- [Parsing expression grammars](parsing-expression-grammars.md)

## Proof depends on

- [Parsing expression grammars](parsing-expression-grammars.md)
- [PEG interpretation is a partial function](peg-interpretation-is-a-partial-function.md)

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>, Section 3.3: the third theorem following the definition of the relation $\Rightarrow_G$ (the $*$-loop condition).
