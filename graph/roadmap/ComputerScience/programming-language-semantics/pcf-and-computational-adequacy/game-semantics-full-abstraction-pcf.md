# Abramsky–Jagadeesan–Malacaria and Hyland–Ong theorem: game semantics full abstraction for PCF

In contrast to continuous Scott domains (which fail full abstraction for sequential PCF because of parallel-OR), game semantics with innocent, well-bracketed strategies provides the first syntax-independent, intensional fully abstract denotational model of PCF.

**Theorem (Abramsky, Jagadeesan, and Malacaria, 2000; Hyland and Ong, 2000).** Let $\mathcal{G}$ be the Cartesian closed category of arenas (or games) and innocent, well-bracketed strategies (quotiented by the intrinsic observational preorder $\lesssim$, equivalently by complete plays). Then the standard denotational interpretation $⟦ - ⟧ : \mathrm{PCF} \to \mathcal{G}/{\approx}$ is:

1. (**Sound and computationally adequate**) For every closed PCF term $M : \mathrm{nat}$ and numeral $n$, $M \Downarrow n$ if and only if $⟦ M ⟧ = ⟦ n ⟧$.
2. (**Compact definability**) Every finite (compact) innocent well-bracketed strategy at any PCF type is the denotation of a closed PCF term.
3. (**Fully abstract**) For any two PCF terms $M, N : \tau$ in context $\Gamma$, $M$ and $N$ are observationally equivalent in PCF ($M \simeq_{\mathrm{obs}} N$) if and only if $⟦ M ⟧ = ⟦ N ⟧$ in the extensional quotient $\mathcal{G}/{\approx}$.

## Depends on

- [Computational adequacy for PCF](adequacy.md)

## Proof depends on

- [Computational adequacy for PCF](adequacy.md)

## Expansion

Formalize Hyland–Ong arenas (moves, Player/Opponent polarity, initial/Question/Answer labels, enabling relation), justified sequences with pointers, Player views $\ulcorner s \urcorner$, legal plays satisfying visibility and well-bracketing, and innocent strategies (functions on P-views). Construct the CCC of arenas and innocent strategies under parallel-composition-plus-hiding, prove sound interpretation of PCF fixpoints via least upper bounds in the inclusion order, prove the Hyland–Ong / AJM Finite Definability Theorem by induction on the size of a compact innocent view-function (compiling view-trees into PCF case-trees), and deduce full abstraction of the intrinsic quotient.

## Sources

- S. Abramsky, R. Jagadeesan, and P. Malacaria, "Full abstraction for PCF", *Information and Computation* 163(2) (2000), 409–470.
- J. M. E. Hyland and C.-H. L. Ong, "On full abstraction for PCF: I, II, and III", *Information and Computation* 163(2) (2000), 285–408.
