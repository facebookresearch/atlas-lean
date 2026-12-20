# The type forced by repeated application to a variable

Work in any well-formed extension $\Gamma_0\Delta$ of the context of the Post construction and write $D=T\to T$. If applying a term $g$ to $n\ge 0$ copies of $a:D$ gives an object in $\Gamma_0\Delta$, then $g$ has a type in $\Gamma_0\Delta$ β-equivalent to

$$
\Pi x_1{:}D.\,\cdots\Pi x_n{:}D.\,B\,x_1\cdots x_n.
$$

The family $B$ is a term in $\Gamma_0\Delta$ of type $D\to\cdots\to D\to\mathsf{Type}$, with $n$ arguments. For $n=0$ the hypothesis concerns $g$ itself and the displayed type is $B$.

## Depends on

- [The λΠ-context for the Post construction](context-for-the-post-construction.md)
- [Objects of the λΠ-calculus](objects.md)
- [Beta reduction on pure type system pseudo-terms is confluent](../../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Proof depends on

- [Typing in a pure type system](../../../calculus-of-constructions/typing-2.md)

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §4, Proposition 4; §1 for typing and conversion.
