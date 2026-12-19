
# A search equilibrium exists in the NTU marriage model

In the [marriage model with search frictions](search-equilibrium-in-the-ntu-marriage-model.md), assume Assumption 1: $f(x, y)$ is strictly increasing in $y$. Then a search equilibrium $(V, M, u)$ exists, and its value function $V$ is differentiable at almost every type.

## Depends on

- [Search equilibrium in the marriage model with nontransferable utility](search-equilibrium-in-the-ntu-marriage-model.md)

## Proof depends on

- [Banach–Alaoglu–Bourbaki theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md): a proof prerequisite.
- [Helly's selection theorem](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md): a proof prerequisite.
- [Lebesgue's theorem: a non-decreasing function on the real line is differentiable almost everywhere](../../../../Analysis/real-functions/differential-calculus/almost-everywhere-differentiability/monotone-differentiable-almost-everywhere.md): a proof prerequisite.

- [Schauder–Tychonoff fixed-point theorem](../../../../Analysis/fixed-point-theory/fixed-points-by-finite-dimensional-approximation/schauder-tychonoff.md): for the existence of a fixed point of the best-response operator.

The rest of the proof is not yet broken down into graph pages: the source finds $V$ as a fixed point of a best-response operator on value functions of bounded variation, and deduces almost-everywhere differentiability from bounded variation; the remaining prerequisites are listed under Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the [Schauder–Tychonoff fixed-point theorem](../../../../Analysis/fixed-point-theory/fixed-points-by-finite-dimensional-approximation/schauder-tychonoff.md) is applied to $T$ on $F$, viewed in $L^\infty$ with its weak-* topology as the dual of $L^1$, which is a Hausdorff locally convex real topological vector space; the source cites V. I. Istrățescu, *Fixed Point Theory: An Introduction*, Reidel, 1981, Theorem 5.1.3 (proof obligation);
- the family $F$ of measurable $V$ with $0 \le V \le \max f$ and total variation at most $B$ is shown compact and convex in the weak-* topology the source uses, through the Banach–Alaoglu theorem and Helly's selection theorem (proof obligation);
- the source's Lemma 8 is established: the map from value functions in $F$ to match indicators is continuous, and the map from match indicators to the unmatched density solving the steady-state equation is well defined and continuous (the source credits part (b) to Shimer and Smith's fundamental matching lemma) (proof obligation);
- the best-response operator $T$ of the source's Appendix B is shown to map $F$ into itself for large $B$ (Appendix D) and to be continuous (Appendix E), and its fixed points are shown to be equilibrium value functions (proof obligation);
- a function of bounded variation is differentiable almost everywhere, as the difference of two monotone functions, is cited from a page (proof obligation).

## Sources
- L. Smith, "The marriage model with search frictions", *Journal of Political Economy* 114(6):1124–1144, 2006, <https://doi.org/10.1086/510440> (version read: the author's copy with the journal pagination, <https://users.ssc.wisc.edu/~lones/wp-content/uploads/2016/12/marriage-JPE.pdf>): Proposition 1 and the discussion after it, and Appendix B–E (the proof of Proposition 1 and of Lemma 8).
