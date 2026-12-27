# The type forced by repeated application to a letter

Let $\Gamma_0\Delta$ be any well-formed extension of the [word encoding context](huets-encoding-of-binary-words-in-lambda-pi.md) in full λΠ. Write $U=T\to T$, so that $a:U$ in $\Gamma_0$.
For $n\geq 0$, suppose that $g\,\underbrace{a\,\cdots\,a}_{n}$ is an [object](objects-in-the-lambda-pi-calculus.md) in $\Gamma_0\Delta$.

Then $g$ has a type $C$ in $\Gamma_0\Delta$ and there is a term $B$ such that, for fresh $x_1,\ldots,x_n$,

$$
\Gamma_0\Delta\vdash B:\underbrace{U\to\cdots\to U\to}_{n}\mathsf{Type},\qquad
C=_\beta \Pi x_1{:}U.\,\cdots\Pi x_n{:}U.\,B\,x_1\cdots x_n.
$$

For $n=0$ the application is $g$ itself, $B$ has type $\mathsf{Type}$, and the product on the right is just $B$.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Objects in the λΠ-calculus](objects-in-the-lambda-pi-calculus.md)
- [Huet's encoding of binary words in λΠ](huets-encoding-of-binary-words-in-lambda-pi.md)

## Proof depends on

- [Subterms of λΠ objects](subterms-of-lambda-pi-objects.md)
- [Pure type systems and the calculus of constructions](../pure-type-systems-and-the-calculus-of.md)
- [Beta reduction on pure type system pseudo-terms is confluent](../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §4, p. 4, opening context and Proposition 4.
