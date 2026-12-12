# Objects of the λΠ-calculus

In the full λΠ-calculus, an **object** in a well-formed context $\Gamma$ is a term $t$ for which there is a term $A$ such that

$$
\Gamma\vdash t:A \qquad\text{and}\qquad \Gamma\vdash A:\mathsf{Type}.
$$

Here $\mathsf{Type}:\mathsf{Kind}$, and a product may range over an object type with codomain of either sort. Type conversion is by β-equivalence.

## Depends on

- [The calculus λP](../the-calculus-lambda-p.md)
- [Pure type systems and the calculus of constructions](../../pure-type-systems-and-the-calculus-of.md)

## Proof depends on

None.

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §1 and §2, Definition 1.
