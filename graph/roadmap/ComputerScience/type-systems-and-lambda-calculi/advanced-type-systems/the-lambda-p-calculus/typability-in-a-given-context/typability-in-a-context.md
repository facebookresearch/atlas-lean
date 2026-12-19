# Typability of a pure term in a context

A pure λ-term $u$ is **typable in** a well-formed λΠ-context $\Gamma$ if there exist a well-formed extension $\Gamma\Delta$ of $\Gamma$ and an object $t$ in $\Gamma\Delta$ whose content is $u$. The extension appends declarations without changing any in $\Gamma$ and may be empty. Equality with the content is equality of pure terms up to renaming bound variables, not β-equivalence.

## Depends on

- [Content of a λΠ-object](content-of-an-object.md)
- [Objects of the λΠ-calculus](objects.md)

## Proof depends on

None.

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §2, immediately after Definition 3, and Remark 1.
