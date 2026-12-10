# Sequential Banach–Alaoglu for closed dual balls

Let $\mathbb K$ be a nontrivially normed field whose closed balls are compact, and let $E$ be a separable seminormed $\mathbb K$-vector space. For a continuous linear functional $f_0:E\to\mathbb K$ and $r\in\mathbb R$, the operator-norm closed ball $\{f:\|f-f_0\|\le r\}$ is sequentially compact in the weak-star topology on the continuous dual. In particular, each sequence of functionals in the ball has a subsequence converging at every $x\in E$ to a continuous linear functional in the same ball. Neither completeness of $E$ nor separability for the dual norm is required.

## Proof sketch

The closed ball is compact in the weak-star topology by Banach–Alaoglu. Evaluate the functionals at the points of a countable dense sequence in $E$. Those evaluations are weak-star continuous, and they separate distinct functionals because continuous functions agreeing on a dense set agree everywhere. The resulting embedding of the compact ball into a countable product of metrizable scalar spaces makes it metrizable. Compactness in this metric implies sequential compactness. The norm defines membership in the ball; it is the weak-star topology, not the norm topology or the weak topology from the bidual, that governs convergence.

## Sources

- Haïm Brézis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011, [DOI 10.1007/978-0-387-70914-7](https://doi.org/10.1007/978-0-387-70914-7), Theorem 3.16 (weak-star compactness of the closed dual unit ball) and Theorem 3.28 (countable-evaluation metrization for a separable Banach space over the reals).
- The mathlib Community, *mathlib4*, [normed weak dual, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/WeakDual.lean#L325-L371), `WeakDual.isSeqCompact_closedBall` and its metrization proof.
