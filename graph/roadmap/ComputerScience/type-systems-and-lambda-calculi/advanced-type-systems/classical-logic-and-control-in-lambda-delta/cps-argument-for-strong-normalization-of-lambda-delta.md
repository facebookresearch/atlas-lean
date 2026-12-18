# The CPS argument for strong normalization of λΔ

For every context $\Gamma$, formula $\varphi$ and term $M$ with $\Gamma \vdash M : \varphi$ in the simply typed λΔ-calculus, the goal is to rule out an infinite reduction of [Domain-free βΔ-reduction and conversion](domain-free-beta-delta-reduction-and-conversion.md) starting at $M$. This includes open terms and allows β and all three Δ rules at any position.

For the term map $t$ of [A CPS translation of λΔ](a-cps-translation-of-lambda-delta.md), the two separate targets on type-free terms $M,N$ are:

1. **Conversion:** if $M =_{\beta\Delta} N$, then $t(M) =_\beta t(N)$.
2. **Infinite reductions:** if an infinite $\beta\Delta$-reduction starts at $M$, then an infinite β-reduction starts at $t(M)$.

## Depends on

- [The λΔ-calculus](the-lambda-delta-calculus.md)
- [Domain-free βΔ-reduction and conversion](domain-free-beta-delta-reduction-and-conversion.md)
- [A CPS translation of λΔ](a-cps-translation-of-lambda-delta.md)
- [Simple type assignment à la Curry](../../simply-typed-lambda-calculus/decision-problems-for-simple-types/simple-type-assignment-a-la-curry.md)
- [β-reduction](../../untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

- [A CPS translation of λΔ](a-cps-translation-of-lambda-delta.md): the typing judgment for the translation.
- [Strong normalization of full beta reduction in the simply typed lambda calculus](../../strong-normalization-of-full-beta-reduction-in-t/full-beta-strongly-normalizing.md): the target theorem for intrinsically typed terms in arbitrary contexts.

## Expansion

- Check conversion and preservation of infinite reductions against proofs for this exact $t$ and the full rule set, including contraction of nested Δ binders.
- If the proof uses a simulation, identify which translation maps each step to one or more β-steps, account for any exceptions and justify the passage back to $t$.
- Use the typing property of $t$ and account for the passage from Curry-style typing of the translated term to the intrinsic formulation of full β-reduction. Relate the Church-style source steps to the domain-free steps, including under binders.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998, §8.6, Propositions 8.6.5 and 8.6.6 (conversion and infinite reductions) and Corollary 8.6.7 (typed normalization) (not read; unverified).
- G. Barthe, J. Hatcliff and M. H. Sørensen, [*A Notion of Classical Pure Type System (Preliminary version)*](https://ir.cwi.nl/pub/1939/1939D.pdf), *Electronic Notes in Theoretical Computer Science* 6 (1997), §1, overview of Section 6 (Rehof and Sørensen deduce strong normalization of λΔ from strong normalization of the simply typed λ-calculus), §6.1 and Theorem 6.1 (the plain CPS translation does not preserve reduction; an optimized translation gives strong normalization of the domain-free systems for β and the rule contracting $(\Delta x.\,M)\,N$, proof omitted), and §8.3.2, Definition 8.4 and the discussion following it (scope of the extended reduction rules, not a proof of the CPS targets).
