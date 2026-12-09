# Cancellation on good residue assignments

For each $p\in\mathcal P_N$, let $\varepsilon_p\le\mu_p$ be the exceptional submeasure of Proposition 3.1, of mass $\eta_p\le p^{-4}$. For sufficiently large $N$, any square-difference-free $A\subseteq[N]$, and **each** good assignment $s$, put $G_{s_v}=L_{[N],\mathcal P_N,Q}f_{s_v}$. There is an absolute constant $C$ such that

$$
\left|\int\prod_{v\in V}G_{s_v}(z_v)\,d\!\bigotimes_{p\in\mathcal P_N}(\mu_p-\varepsilon_p)\right|\le C N^{-\sigma_0}.
$$

The law here is **not** the full product law. After division by $1-\eta_p$, each nonexceptional factor has a uniform marginal on pairs with strict square increment along a directed cycle edge. Partition $[N]$ into consecutive intervals. If the cycle labels do not all select the same interval, some directed edge goes from an earlier interval to a later one. After truncating the other slots, the ordered kernel estimate bounds that edge. The all-equal interval assignments are bounded separately. Multiplying the normalized bound by $\prod_p(1-\eta_p)\le1$ recovers the displayed submeasure bound. This argument does not require the lifts to be pointwise nonnegative.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)
- [Exact low Fourier coefficients on a residue fiber](square-step-fiber-coefficients.md)
- [Positive proportion of good cycle residues](good-square-residue-assignments.md)

## Proof depends on

- [A signed square kernel on ordered supports](ordered-square-kernel-estimate.md)
- The strict-square pair marginal (Lemma 3.6), conductor decay (Lemma 4.3), and uniform lift moments (Lemma 5.2).

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=40), September 24, 2026, Proposition 8.2, (8.2) (p. 40), and the ordered-pair and error estimates (8.10)–(8.11) (p. 43).
- [Bound for the normalized good law](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/IntervalContraction.lean#L20-L32), in the accompanying public formalization.
- [Exceptional mass and decomposition of the full law](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/TupleWeights.lean#L118-L135), in the accompanying public formalization.
