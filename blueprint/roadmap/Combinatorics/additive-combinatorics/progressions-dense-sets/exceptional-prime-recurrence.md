# The weighted recurrence over exceptional prime sets

For $B\subseteq\mathcal P_N$, put $q_B=\prod_{p\in B}p$, $\eta_B=\prod_{p\in B}\eta_p$ and $n_B=\lceil N/(M_0q_B)^2\rceil$. Thus $\eta_\varnothing=q_\varnothing=1$ and $n_\varnothing=\lceil N/M_0^2\rceil$. With $u_N=(1+M_0^2N^{2\tau-1})^d-1$, the recurrence in Proposition 9.1 is

$$
\mathcal Y(N)\le K N^{-\sigma_0}+(1+u_N)\left((1-\rho)\mathcal Y(n_\varnothing)+\rho\!\!\sum_{\substack{\varnothing\ne B\subseteq\mathcal P_N\\q_B\le N^\tau}}\eta_B\mathcal Y(n_B)\right).
$$

Here $K$ and the threshold $N_1\ge2$ are absolute; the inequality is for all $N\ge N_1$, before choosing any induction constant. Nongood assignments use the transfer at $B=\varnothing$. For good assignments, separate the nonexceptional product from the full product by inclusion–exclusion **on the measures**. The summand indexed by $B$ uses $\varepsilon_p$ on $B$ and the full $\mu_p$ off $B$; its mass is $\eta_B$. Take absolute values only after integrating the signed product.

The choice of $P$ gives $\sum_{B\ne\varnothing}q_B\eta_B=\prod_{p\in\mathcal P_N}(1+p\eta_p)-1\le 1/4$. Thus the terms with $q_B>N^\tau$ are absorbed into $K N^{-\sigma_0}$ by the moment bound. For the remaining terms the weight $\eta_B$ multiplies both the child bound and its additive error. The common factor $1+u_N$ bounds $( (M_0q_B)^2 n_B/N )^d$ and tends to one; there is no unweighted error per subset.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)
- [Positive proportion of good cycle residues](good-square-residue-assignments.md)

## Proof depends on

- [Transfer to a shorter square-step interval](square-step-transfer.md)
- [Cancellation on good residue assignments](good-residue-square-contraction.md)
- Uniform moments of the signed lifts for the large-product tail (Lemma 5.2).

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=44), September 24, 2026, Proposition 9.1, (9.2)–(9.8) (p. 44), (9.9)–(9.12) (p. 45), and averaging over assignments (p. 46).
- [Full-law average and exceptional-submeasure split](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/FunctionalSplit.lean#L48-L89), in the accompanying public formalization.
- [Mass-weighted transfer at the ceiling child](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/MixedTransfer.lean#L66-L86), in the accompanying public formalization.
- [Weighted prime budget and large-product tail](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/ExceptionalBudget.lean#L51-L98), in the accompanying public formalization.
- [Small- and large-product sums and the good-event average](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/InductiveBounds.lean#L64-L132), in the accompanying public formalization.
