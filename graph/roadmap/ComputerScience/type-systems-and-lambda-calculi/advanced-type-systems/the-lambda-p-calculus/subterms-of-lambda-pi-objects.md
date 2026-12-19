# Subterms of λΠ objects

Suppose $M$ is an [object](objects-in-the-lambda-pi-calculus.md) of the full λΠ-calculus in $\Gamma$: there is an $A$ with $\Gamma\vdash M:A$ and $\Gamma\vdash A:\mathsf{Type}$. Then one of the following holds:

- $M$ is a variable.
- $M=L\,N$, and $L$ and $N$ are both objects in $\Gamma$.
- $M=\lambda x{:}B.\,N$, and $N$ is an object in $\Gamma,x{:}B$.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Objects in the λΠ-calculus](objects-in-the-lambda-pi-calculus.md)

## Proof depends on

- [Beta reduction on pure type system pseudo-terms is confluent](../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)
- [Pure type systems and the calculus of constructions](../pure-type-systems-and-the-calculus-of.md)

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §2, p. 3, Definition 1 and Proposition 1.
