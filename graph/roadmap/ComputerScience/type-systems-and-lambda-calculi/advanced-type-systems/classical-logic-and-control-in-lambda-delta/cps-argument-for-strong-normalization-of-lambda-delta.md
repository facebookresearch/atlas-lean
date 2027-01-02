# The CPS argument for strong normalization of λΔ

For every context $\Gamma$, formula $\varphi$ and term $M$ with $\Gamma \vdash M : \varphi$ in the simply typed λΔ-calculus, the goal is to rule out an infinite reduction of [Domain-free βΔ-reduction and conversion](domain-free-beta-delta-reduction-and-conversion.md) starting at $M$. This includes open terms and allows β and all three Δ rules at any position.

For the term map $t$ of [A CPS translation of λΔ](a-cps-translation-of-lambda-delta.md), the two separate targets on type-free terms $M,N$ are:

1. **Conversion:** if $M =_{\beta\Delta} N$, then $t(M) =_\beta t(N)$.
2. **Infinite reductions:** if an infinite $\beta\Delta$-reduction starts at $M$, then an infinite β-reduction starts at $t(M)$.

## Depends on

- [The λΔ-calculus](the-lambda-delta-calculus.md)
- [Domain-free βΔ-reduction and conversion](domain-free-beta-delta-reduction-and-conversion.md)
- [A CPS translation of λΔ](a-cps-translation-of-lambda-delta.md)
- [Simple type assignment à la Curry](../../simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/decision-problems-for-simple-types/simple-type-assignment-a-la-curry.md)
- [β-reduction](../../untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

- [A CPS translation of λΔ](a-cps-translation-of-lambda-delta.md): the typing judgment for the translation.
- [Strong normalization of full beta reduction in the simply typed lambda calculus](../../simply-typed-lambda-calculus-semantics-typing-normalization/strong-normalization-of-full-beta-reduction-in-t/full-beta-strongly-normalizing.md): the target theorem for intrinsically typed terms in arbitrary contexts.

## Expansion

- Check conversion separately for the displayed $t$. For strong normalization, verify preservation of typing and of infinite reductions for this same $t$ and the full rule set. β-convertibility alone does not suffice.
- Define an optimized translation $u$ and justify the transfer of infinite β-reductions from $u(M)$ to $t(M)$ for every type-free term $M$. One sufficient condition to check is that $t(M)$ reduces to $u(M)$ in zero or more β-steps.
- For each source step $M \to_{\beta\Delta} N$, establish a reduction from $u(M)$ to $u(N)$ in all source contexts, including under both binders and on either side of an application. Require at least one β-step for β and for Δ-application.
- For the other two Δ rules, including contraction of nested Δ binders, allow zero or more β-steps. Exclude an infinite suffix of steps simulated by zero β-steps, for example by proving that both rules strictly decrease source term size, counting one node per variable occurrence, application or binder.
- Relate Church-style source steps to domain-free steps, including under binders. For the target, represent each Curry-style typing derivation by an intrinsically typed term with a fixed ordering of the context, including open contexts. Show that from any such representative, each named β-step lifts to one or more intrinsic full β-steps at the same type in the same context, ending at a representative of the reduct up to renaming of bound variables.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998, §8.6, Propositions 8.6.5 and 8.6.6 (conversion and infinite reductions) and Corollary 8.6.7 (typed normalization) (not read; unverified).
- G. Barthe, J. Hatcliff and M. H. Sørensen, [*A Notion of Classical Pure Type System (Preliminary version)*](https://ir.cwi.nl/pub/1939/1939D.pdf), *Electronic Notes in Theoretical Computer Science* 6 (1997), §1, overview of Section 6 (Rehof and Sørensen deduce strong normalization of λΔ from strong normalization of the simply typed λ-calculus), §6.1 and Theorem 6.1 (the plain CPS translation does not preserve reduction; an optimized translation gives strong normalization of the domain-free systems for β and the rule contracting $(\Delta x.\,M)\,N$, proof omitted), and §8.3.2, Definition 8.4 and the discussion following it (scope of the extended reduction rules, not a proof of the CPS targets).
