# Head symbols after application in λΠ

For a well-typed β-normal term in the full λΠ-calculus, call the variables bound by its initial string of λ-abstractions its *top variables*. After these abstractions, the *head* is the variable or sort at the left of the application chain, or the symbol $\Pi$ if the body is a product. Compare variables up to consistent renaming of binders.

Let $t,u_1,\ldots,u_n,v$ be β-normal terms, with $n\geq 0$. Suppose $t\,u_1\cdots u_n$ is well typed in a context $\Gamma$ and has β-normal form $v$. Then the head of $t$ is either a top variable of $t$ or the head of $v$.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Pure type systems and the calculus of constructions](../pure-type-systems-and-the-calculus-of.md)

## Proof depends on

- [Beta reduction on pure type system pseudo-terms is confluent](../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §1, p. 3 (head and top variables), and §4, Proposition 5, pp. 4–5.
