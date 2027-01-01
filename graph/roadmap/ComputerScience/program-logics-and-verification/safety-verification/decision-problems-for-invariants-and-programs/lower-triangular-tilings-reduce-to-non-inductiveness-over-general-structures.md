# Infinite lower-triangular tilings reduce to non-inductiveness of a universal-existential invariant over general structures

From a lower-triangular infinite-tiling problem, a finite tile set $T$ with adjacency relations $H, V$, one can compute an EPR transition relation $\delta$ that places one tile per step on the lower-triangular board $\{(i, j) : i \le j\}$ indexed by a total order, maintaining a relation $P$ propagated from each placed position to the next and a flag $f$ cleared when $P$ fails at the newly placed position, and a $\forall^*\exists^*$ sentence $I$ stating that the placed tiles form a valid partial tiling, that $P$ is preserved by the successor of placed positions, and that $f$ holds, such that $I$ is inductive for $\delta$ over general structures if and only if no tiling of $\{(i, j) \in \mathbb N \times \mathbb N : i \le j\}$ respects $H$ and $V$. Here, over a relational vocabulary $\Sigma$ and its primed copy $\Sigma'$, a $\forall^*\exists^*$ sentence over $\Sigma$ has the form $\forall \vec x\, \exists \vec y\, \alpha$ and an EPR transition relation the form $\exists \vec x\, \forall \vec y\, \alpha$ over $\Sigma \uplus \Sigma'$, with $\alpha$ quantifier-free, and a sentence $I$ over $\Sigma$ is inductive for $\delta$ when $I \wedge \delta \rightarrow I'$ is valid, where $I'$ is $I$ with every symbol replaced by its primed copy.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Define lower-triangular infinite-tiling problems and their solutions (Feldman, Padon, Immerman, Sagiv and Shoham, Definition A.4).
- Prove that universal sentences can state that $\le$ is a total order with least element $0$ and that $\mathrm{pred}(j, i)$ implies $j < i$ with no element strictly between $j$ and $i$ (stated without proof in Feldman, Padon, Immerman, Sagiv and Shoham, proof of Theorem A.1 and footnote 12).

## Sources

- Y. M. Y. Feldman, O. Padon, N. Immerman, M. Sagiv and S. Shoham, "Bounded Quantifier Instantiation for Checking Inductive Invariants", *Logical Methods in Computer Science* 15(3), 2019, doi:10.23638/LMCS-15(3:18)2019; read as arXiv:1710.08668v3, <https://arxiv.org/abs/1710.08668v3>: Appendix A.2: Definition A.4, Theorem A.3 and its proof.
