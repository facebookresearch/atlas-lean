# Global stability and list replicability of learning rules

Let $X$ be countable with measurable singletons, let $H\subseteq\{0,1\}^X$, and let $\mathrm{er}_D(h)$ be the probability that $h$ mislabels an example drawn from $D$. A probability distribution $D$ on $X\times\{0,1\}$ is realizable if $\inf_{h\in H}\mathrm{er}_D(h)=0$. Learners are deterministic; their output hypotheses need not belong to $H$.

- A rule $A$ on samples of size $n$ is **$\eta$-globally stable on realizable distributions** if each such $D$ has some $h_D$ with $\Pr_{S\sim D^n}[A(S)=h_D]\ge\eta$. The **global stability parameter** $\rho(H)$ is the supremum of $\eta\in[0,+\infty]$ such that for every $\varepsilon>0$ some $n$ and some rule have this property with $\mathrm{er}_D(h_D)\le\varepsilon$ for the same $h_D$.
- A family of rules $(A_n)_{n\ge0}$ is **$(\varepsilon,L)$-list replicable** if for every $\delta>0$ there is a sample size $n$ such that for every realizable $D$ there are $L$ hypotheses of error at most $\varepsilon$, and $A_n(S)$ for $S\sim D^n$ belongs to the list with probability at least $1-\delta$. The **list replicability number** $\mathrm{LR}(H)$ is the least nonnegative integer $L$ that works for every $\varepsilon>0$ (with the family allowed to depend on $\varepsilon$), or $+\infty$ if there is none.

The agnostic parameters $\rho_{\mathrm{agn}}$ and $\mathrm{LR}_{\mathrm{agn}}$ used here impose the corresponding conditions for every $D$, replacing the accuracy condition on each hypothesis $h$ by $\mathrm{er}_D(h)\le\inf_{h'\in H}\mathrm{er}_D(h')+\varepsilon$.

If no realizable distribution exists, $\rho(H)=+\infty$ and $\mathrm{LR}(H)=0$. For finite $H$, $\rho(H)\ge1/|H|$ and $\mathrm{LR}(H)\le|H|$, taking $1/0=+\infty$. Unlike shared-randomness replicability, the rules here do not use a shared random seed.

## Sources

- M. Bun, R. Livni, S. Moran, "An Equivalence Between Private Classification and Online Prediction", FOCS (2020), arXiv:2003.00563v3, Section 1.1.1, Definition 4 (global stability with respect to one distribution).
- Z. Chase, S. Moran, A. Yehudayoff, "Stability and Replicability in Learning", 2023 IEEE 64th Annual Symposium on Foundations of Computer Science (FOCS 2023), <https://doi.org/10.1109/FOCS57990.2023.00148>; numbering of arXiv:2304.03757v2 (arXiv title "Replicability and Stability in Learning"), Section 2: Definitions 1 and 2 (Section 2.1), Definition 3 (Section 2.2, shared-randomness replicability), Definitions 4 and 5 (Section 2.3), and the remarks after Definitions 2 and 5; Section 3.4.
- P. Dixon, A. Pavan, J. Vander Woude, N. V. Vinodchandran, "List and Certificate Complexities in Replicable Learning", NeurIPS (2023), arXiv:2304.02240v1, Section 5.1, Definition 5.4.
- `CSLibExt/MachineLearning/PACLearning/GlobalStability.lean`, namespace `Cslib.MachineLearning.PACLearning`: the definitions `IsGloballyStable`, `globalStabilityParameter`, `IsListReplicable`, `listReplicabilityNumber`, `agnosticGlobalStabilityParameter` and `agnosticListReplicabilityNumber` (with `IsAgnosticListReplicable`), and the theorems `inv_card_le_globalStabilityParameter` and `listReplicabilityNumber_le_card`.
