# Compact generation is a coreflection

Fix a universe $u$ and let all spaces and compact Hausdorff probes be $u$-small. The assignment $X\mapsto k_uX$ is right adjoint to the full inclusion $\mathsf{CG}_u\hookrightarrow\mathrm{TopCat}_u$. Its counit is the identity function $k_uX\to X$. For $A\in\mathsf{CG}_u$, a function $A\to k_uX$ is continuous exactly when its composite $A\to X$ is continuous. In particular, $k_u(k_uX)=k_uX$ as topologies.

## Proof sketch

A compact probe into $X$ is continuous into $k_uX$ by the final-topology definition. Consequently the continuous compact probes into $X$ and into $k_uX$ are identical, giving idempotence. If $f:A\to X$ is continuous and $A$ is compactly generated, each compact probe $K\to A$ has continuous composite into $k_uX$; the compact-generation criterion then proves continuity of $f:A\to k_uX$. The reverse implication follows from the counit. These bijections are natural and give the adjunction.

## Depends on

- [Compactly generated topology](compactly-generated-topology.md)
- [U compactly generated space](u-compactly-generated-space.md)
- [Compactly generated category](compactly-generated-category.md)
- [Compactly generated forgetful functor](compactly-generated-forgetful-functor.md)

## Proof depends on

- [Fixed-universe compact Hausdorff probe comparison](compact-hausdorff-probe-universe-comparison.md)

## Sources

- R. M. Vogt, Convenient categories of topological spaces for homotopy theory, Archiv der Mathematik 22 (1971), 545–555. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Vogt71.pdf), Proposition 1.2(a–f), Lemma 1.3 and Corollary 1.4, pp. 546–547; compact-Hausdorff example Theorem 5.1(a), p. 554.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/CompactlyGeneratedSpace.lean), continuous_from_uCompactlyGeneratedSpace; lines 134–138; compact-probe continuity lines 72–76.
