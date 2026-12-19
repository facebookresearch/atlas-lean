# Normal forms tested by identity arguments in λΠ

Work in the [word encoding context](huets-encoding-of-binary-words-in-lambda-pi.md) $\Gamma_0$ of full λΠ. Write $U=T\to T$ and $I=\lambda y{:}T.\,y$. Suppose $t$ is β-normal and, for $n\geq 0$,

$$
\Gamma_0\vdash t:\underbrace{U\to\cdots\to U\to}_{n}T,
\qquad t\,\underbrace{I\,\cdots\,I}_{n}\text{ has β-normal form }c.
$$

Then there is a sequence $i_1,\ldots,i_p$ of indices from $\{1,\ldots,n\}$ such that, up to renaming bound variables,

$$
t=\lambda x_1{:}U.\,\cdots\lambda x_n{:}U.\,x_{i_1}(\cdots(x_{i_p}\,c)\cdots).
$$

The sequence may repeat indices or be empty. For $p=0$ the body is $c$; for $n=0$ there are no binders or arguments and only the empty sequence is possible.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Huet's encoding of binary words in λΠ](huets-encoding-of-binary-words-in-lambda-pi.md)

## Proof depends on

- [Head symbols after application in λΠ](head-symbols-after-application-in-lambda-pi.md)
- [Pure type systems and the calculus of constructions](../pure-type-systems-and-the-calculus-of.md)
- [Beta reduction on pure type system pseudo-terms is confluent](../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §4, opening context on p. 4 and Proposition 6 on p. 5.
