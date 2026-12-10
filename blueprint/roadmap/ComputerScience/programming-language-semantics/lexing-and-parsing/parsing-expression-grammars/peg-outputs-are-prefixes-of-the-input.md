# PEG outputs are prefixes of the input

This page concerns the successful outcomes of the interpretation of a parsing expression grammar. It asks how the string that an expression outputs on success relates to the input string it was given.

Let $G$ be a [parsing expression grammar](parsing-expression-grammars.md) with interpretation $\Rightarrow$ (written $\Rightarrow_G$ in the source). Here $V_T$ is the finite set of terminal symbols of $G$, and $V_T^*$ is the set of finite strings over $V_T$. The interpretation $\Rightarrow$ relates a pair $(e, x)$, where $e$ is a parsing expression of $G$ and $x \in V_T^*$ is an input string, to a pair $(n, o)$. In that pair, $n \geq 0$ is a step count and $o$ is an outcome: either a string in $V_T^*$, which indicates success, or a distinguished symbol $f \notin V_T$, which indicates failure. One writes $(e, x) \Rightarrow (n, o)$ when the two pairs are related. A string $y$ is a prefix of $x$ when $x = yz$ for some $z \in V_T^*$.

**Theorem.** If $(e, x) \Rightarrow (n, y)$ with $y \in V_T^*$, then $y$ is a prefix of $x$.

The result is proved by induction on step counts.

## Depends on

- [Parsing expression grammars](parsing-expression-grammars.md)

## Proof depends on

- [Parsing expression grammars](parsing-expression-grammars.md)

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>, Section 3.3: the first theorem following the definition of the relation $\Rightarrow_G$ (outputs are prefixes of the input).
