# Content of a λΠ-object

The **content** $|t|$ of an object $t$ in a λΠ-context $\Gamma$ is the pure λ-term obtained by the following recursion:

$$
|x|=x,\qquad |u\,v|=|u|\,|v|,\qquad
|\lambda x{:}U.\,u|=\lambda x.\,|u|.
$$

In the abstraction clause the body is taken in $\Gamma,x{:}U$. Pure terms have variables, application and unannotated abstraction; bound names are considered up to renaming. Erasure does not perform β-reduction.

## Depends on

- [Objects of the λΠ-calculus](objects.md)
- [Named, de Bruijn and locally nameless lambda terms](../../../syntax-with-binders/named-de-bruijn-and-locally-nameless-lambda-terms.md)

## Proof depends on

- [Forms of λΠ-objects](forms-of-objects.md)

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §2, Definitions 2–3 and Proposition 1.
