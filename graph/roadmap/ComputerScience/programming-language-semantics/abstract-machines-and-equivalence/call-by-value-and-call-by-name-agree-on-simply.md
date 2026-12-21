# Call-by-value and call-by-name agree on simply typed terms

Assume that outside every finite set of names there is another name, and let $t$ be a closed simply typed $\lambda$-term. Then call-by-value reduction takes $t$ to a value $v$, call-by-name reduction takes $t$ to a value $w$, and $t$, $v$ and $w$ all reduce by full $\beta$-reduction to one $\beta$-normal form $n$. In particular $v =_\beta w$.

## Remarks

In the source's terms: every reduction sequence from a closed well-typed term is finite (Girard, Lafont and Taylor, Section 4.4 and Chapter 6), so call-by-value evaluation of $t$ ends in a value $v$ and call-by-name evaluation ends in a weak head normal form $w$; both are $\beta$-reducts of $t$, so by the Church–Rosser property (Section 4.1) they reduce to the unique $\beta$-normal form of $t$. The terms are in locally nameless form, which is where the supply of fresh names is used.

The agreement depends on termination (Plotkin, Section 1). In PCF, let $\Omega$ be a closed divergent term of type $\mathrm{nat}$ such as $\mathrm{fix}\, x.\, x$. Then $(\lambda x.\, 0)\, \Omega$ evaluates to $0$ under call by name, which substitutes the unevaluated argument, but diverges under call by value, which first evaluates the argument; call-by-name reduction in PCF is [deterministic](../pcf-and-computational-adequacy/deterministic-2.md).

## Informally uses

- [Termination of the call-by-value simply typed lambda calculus](../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/normalization-of-the-simply-typed-lambda-calculu/terminates-closed.md): the source's argument starts from this termination, there for de Bruijn terms.

## Sources

- J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press, 1989: Section 4.4 and Chapter 6 (strong normalization of the simply typed lambda calculus) and Section 4.1 (Church–Rosser property and uniqueness of normal forms). The agreement statement is derived on this page from these two results.
- G. D. Plotkin, "Call-by-name, call-by-value and the λ-calculus", *Theoretical Computer Science* 1(2):125–159, 1975, <https://homepages.inf.ed.ac.uk/gdp/publications/cbn_cbv_lambda.pdf>: Section 1 (the two calling mechanisms and terms on which they differ).
