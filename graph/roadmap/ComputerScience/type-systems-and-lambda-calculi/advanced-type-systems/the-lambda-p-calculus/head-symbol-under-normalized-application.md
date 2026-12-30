# A head symbol not bound at the top survives normalized application

In a well-typed β-normal λP term, remove its maximal initial sequence of abstractions. Their bound variables are its **top variables**. The remaining body is either a variable or sort applied to zero or more arguments, in which case that variable or sort is the **head symbol**, or a product, in which case the head symbol is $\Pi$. Bound names are compared up to α-renaming; a variable bound by a leading abstraction is distinguished from any free variable with the same written name.

**Lemma.** Let $n\ge 0$ and let $t,u_1,\ldots,u_n,v$ be β-normal terms. If the left-associated application $t\,u_1\cdots u_n$ is well-typed in a well-formed λP context and has β-normal form $v$, then the head symbol of $t$ is either a top variable of $t$ or the head symbol of $v$. For $n=0$ the application means $t$ itself.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [β-reduction](../../untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof

Applying the arguments can consume initial abstractions and substitute for their variables. If the head is not one of the top variables, these substitutions leave the head of the body unchanged, though they may create redexes in its subterms. Reducing those redexes does not turn the head into an abstraction. If any initial abstractions remain, the unchanged head is still read below them; if there are surplus arguments, they cannot produce a β-redex at that head. Thus the head symbol is preserved in the normal form.

## Sources

- Gilles Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, <https://doi.org/10.1007/BFb0037103>. In the [author's version](https://arxiv.org/pdf/2306.07599v1), §1, p. 3 defines head symbols and top variables; §4, Proposition 5, pp. 4–5 states and proves head preservation.
