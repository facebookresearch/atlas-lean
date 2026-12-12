# Head symbol of a normal λΠ-term

For a well-typed β-normal λΠ-term, strip its leading abstractions $\lambda x_1{:}A_1.\,\cdots\lambda x_k{:}A_k$. The **head symbol** is defined from the remaining body. If that body is $z\,u_1\cdots u_m$, where $z$ is a variable or a sort and $m$ may be zero, its head symbol is $z$. If the body is a product $\Pi x{:}A.\,B$, its head symbol is the symbol $\Pi$. The variables $x_1,\ldots,x_k$ bound by the stripped abstractions are called the *top variables*.

## Depends on

- [The calculus λP](../the-calculus-lambda-p.md)
- [Beta reduction on pure type system pseudo-terms is confluent](../../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Proof depends on

None.

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §1, last paragraph (head symbol and top variables).
