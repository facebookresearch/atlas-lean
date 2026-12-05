# Splitting a pure sequence with finitely presented quotient

Let $0\to A\xrightarrow{i}B\xrightarrow{q}C\to0$ be a short exact sequence
of ordinary modules over a commutative unital ring $R$, with $C$ finitely
presented. The sequence is universally exact if and only if $q$ has
an $R$-linear section. No projectivity of $C$ is assumed.

## Proof sketch

Choose finite generators of $C$ and their finite list of defining relations.
Lift the generators to $B$. The values of the defining relations on these
lifts lie in the image of $i$; choose their preimages in $A$. Apply finite
equation lifting to these preimages, using the generator lifts as the
solution in $B$. Subtract the images of the resulting corrections from the
generator lifts. The corrected lifts kill the defining relations and descend
to the required section. Conversely a split sequence stays split under
tensoring, since the section and retraction identities are preserved.

## Sources

- [The Stacks Project, Algebra, pure splitting with finitely presented quotient](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L19820-L19840)
- [The Stacks Project, Algebra, correcting a finite presentation lift](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L19730-L19768)

## Depends on

- [Universally exact short module sequences](universally-exact-short-module-sequences.md)
- [Kernel presentation agrees with finite free presentation over a ring](../../coherence-and-products/tensor-tests/kernel-presentation-and-finite-free-ladder.md)

## Proof depends on

- [Finite equation lifting through pure embeddings](finite-equation-lifting-through-pure-embeddings.md)
- [A finite presentation gives a finite free right-exact ladder](../../finite-presentations-and-tensor-products/finite-presentation-right-exact-free-ladder.md)
