# Normal terms that give a variable at identity arguments

In the fixed context $\Gamma_0$ of the Post construction, put $D=T\to T$ and $I=\lambda y{:}T.\,y$. Let $t$ be a β-normal term of type $D\to\cdots\to D\to T$ with $n$ arguments. If the normal form of $t$ applied to $n$ copies of $I$ is $c$, then, up to renaming bound variables, $t$ has the form

$$
\lambda x_1{:}D.\,\cdots\lambda x_n{:}D.\,x_{i_1}\bigl(\cdots(x_{i_p}\,c)\cdots\bigr)
$$

for a sequence of indices $i_1,\ldots,i_p$ in $\{1,\ldots,n\}$. The sequence may repeat indices and may be empty; when $p=0$ the body is $c$.

## Depends on

- [The λΠ-context for the Post construction](context-for-the-post-construction.md)
- [Beta reduction on pure type system pseudo-terms is confluent](../../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Proof depends on

- [Typing in a pure type system](../../../calculus-of-constructions/typing-2.md)
- [Head symbol of a normal λΠ-term](head-symbol.md)

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §4, Proposition 6 (in the displayed context of §4).
