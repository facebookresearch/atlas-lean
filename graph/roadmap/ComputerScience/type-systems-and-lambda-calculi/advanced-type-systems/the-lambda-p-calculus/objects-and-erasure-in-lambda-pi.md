# Erasure of λΠ objects and typability of pure terms

The *content* of a [λΠ object](objects-in-the-lambda-pi-calculus.md) is a pure term (a variable, an application of pure terms or an abstraction without a type annotation). The erasure rules are

$$
|x|=x,\qquad |M\,N|=|M|\,|N|,\qquad |\lambda x{:}A.\,M|=\lambda x.\,|M|.
$$

A pure term $u$ is *typable over* $\Gamma$ if there is a well-formed extension $\Gamma\Delta$, possibly with $\Delta$ empty, and an object $M$ in $\Gamma\Delta$ with $|M|=u$. The type of $M$ is not an input to this predicate.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Objects in the λΠ-calculus](objects-in-the-lambda-pi-calculus.md)
- [Untyped locally closed term model](../../system-f/the-existing-untyped-beta-conversion-term-model/model.md)

## Proof depends on

- [Subterms of λΠ objects](subterms-of-lambda-pi-objects.md)

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §2, p. 3, Proposition 1, Definitions 2–3 and the paragraph following Definition 3.
