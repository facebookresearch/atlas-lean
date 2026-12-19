# Halting tilings reduce to non-inductiveness of a universal-existential invariant over finite structures

From a halting-tiling problem, a finite tile set $T$ with tiles $T_{\mathrm{start}}, T_{\mathrm{halt}}$ and adjacency relations $H, V$, one can compute an EPR transition relation $\delta$ that places one tile per step on a rectangular board indexed by a total order, and a $\forall^*\exists^*$ sentence $I$ stating that every placed tile other than the last one has a correctly adjacent tile in the next board position and that $T_{\mathrm{halt}}$ does not end a row, such that $I$ is inductive for $\delta$ over finite structures if and only if no finite rectangular tiling respects $H$ and $V$ and has $T_{\mathrm{start}}$ in its top left corner and $T_{\mathrm{halt}}$ at the end of a row. Here, over a relational vocabulary $\Sigma$ and its primed copy $\Sigma'$, a $\forall^*\exists^*$ sentence over $\Sigma$ has the form $\forall \vec x\, \exists \vec y\, \alpha$ and an EPR transition relation the form $\exists \vec x\, \forall \vec y\, \alpha$ over $\Sigma \uplus \Sigma'$, with $\alpha$ quantifier-free, and a sentence $I$ over $\Sigma$ is inductive for $\delta$ when $I \wedge \delta \rightarrow I'$ is valid, where $I'$ is $I$ with every symbol replaced by its primed copy.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Define halting-tiling problems and their solutions (Feldman, Padon, Immerman, Sagiv and Shoham, Definition A.2).
- Prove that universal sentences can state that $\le$ is a total order with least element $0$ and that $\mathrm{pred}(j, i)$ implies $j < i$ with no element strictly between $j$ and $i$ (stated without proof in Feldman, Padon, Immerman, Sagiv and Shoham, proof of Theorem A.1 and footnote 12).

## Sources

- Y. M. Y. Feldman, O. Padon, N. Immerman, M. Sagiv and S. Shoham, "Bounded Quantifier Instantiation for Checking Inductive Invariants", *Logical Methods in Computer Science* 15(3), 2019, doi:10.23638/LMCS-15(3:18)2019; read as arXiv:1710.08668v3, <https://arxiv.org/abs/1710.08668v3>: Appendix A.1: Definition A.2, Theorem A.1 and its proof.
