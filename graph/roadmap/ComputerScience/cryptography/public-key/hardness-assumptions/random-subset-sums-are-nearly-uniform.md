# Random subset sums of uniform group elements are nearly uniform

Let $G$ be a finite abelian group and $l \ge 1$ an integer. For $g = (g_1, \dots, g_l) \in G^l$ let $P_g$ be the distribution on $G$ of $\sum_{i \in S} g_i$ for a subset $S \subseteq \{1, \dots, l\}$ chosen uniformly among all $2^l$ subsets, and let $\Delta(P_g) = \sum_{h \in G} \bigl|P_g(h) - 1/|G|\bigr|$ be its distance from the uniform distribution on $G$. When $g$ is uniform on $G^l$, the expectation of $\Delta(P_g)$ is at most $\sqrt{|G|/2^l}$, and $\Delta(P_g) > (|G|/2^l)^{1/4}$ holds with probability at most $(|G|/2^l)^{1/4}$.

## Depends on

None.

## Proof depends on

- [Cauchy–Schwarz for finite sums](../../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md): from the $\ell_2$ norm of $P_g - 1/|G|$ to $\Delta(P_g)$, and from the mean square to the mean over the $|G|^l$ choices of $g$
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md): the second bound

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1, whose numbering and pages are used: Claim 5.3 and its proof, p. 33, presented there as an instance of the leftover hash lemma, with its proof included. <https://arxiv.org/abs/2401.03703v1>
