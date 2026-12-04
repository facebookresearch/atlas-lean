# Compact Hausdorff probes in a fixed universe

Fix Grothendieck universes $\mathcal U\in\mathcal V$. Let $\mathsf{Top}_{\mathcal U}$ contain the topological spaces with underlying sets in $\mathcal U$, and take as probes all compact Hausdorff spaces with underlying sets in $\mathcal U$. Vogt's compact-probe coreflection for this fixed-universe test category gives, on each $X\in\mathsf{Top}_{\mathcal U}$, exactly the topology defined by the native $\mathrm{TopologicalSpace.compactlyGenerated}^{u,u}X$. Thus its fixed objects and continuous maps are the category represented by $\mathrm{CompactlyGenerated}^{u,u}$. The family of probe maps and its total evaluation space may be $\mathcal U$-large; this auxiliary indexing family is formed in $\mathcal V$, while the output topology remains on the same $\mathcal U$-small set.

Explicitly, a subset $A\subseteq X$ is open in this topology exactly when $f^{-1}(A)$ is open for every $\mathcal U$-small compact Hausdorff $K$ and every originally continuous $f:K\to X$. This is a fixed-universe comparison; it does not identify the category with the condition quantified over compact spaces in every larger universe. No Hausdorffness condition on $X$ or closed-image condition for compact probes is imposed.

## Proof sketch

The native construction takes the final topology of the evaluation function

$$
\coprod_{(K,f)}K\longrightarrow X,\qquad(k\in K)\longmapsto f(k),
$$

where $(K,f)$ ranges over the same fixed-universe compact Hausdorff probes and continuous maps as Vogt's comma-diagram construction. The final-topology open-set criterion and the coproduct open-set criterion give exactly the displayed test for $A$. Vogt's Lemma 1.1 uses that identical criterion on the same underlying set, so the two topologies are equal. The native compact-generation predicate is equivalent to equality with this topology. Both category structures then have the same object data and continuous-map morphisms.

Vogt's compact-Hausdorff example uses only products, closed subspaces, and compact evaluation constructions of test objects. These preserve $\mathcal U$-smallness, and the proofs may use the larger indexing family in $\mathcal V$. Therefore its fixed-universe coreflection, k-product and exponential-law arguments retain their stated domains. This does not use an unproved assertion that every larger compact probe has a $\mathcal U$-small compact-Hausdorff factor.

## Depends on

- [Compactly generated topology](compactly-generated-topology.md)
- [U compactly generated space](u-compactly-generated-space.md)
- [Compactly generated category](compactly-generated-category.md)
- [Compactly generated category instance](compactly-generated-category-instance.md)

## Sources

- R. M. Vogt, Convenient categories of topological spaces for homotopy theory, Archiv der Mathematik 22 (1971), 545–555. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Vogt71.pdf), Section 1, Lemma 1.1 and Proposition 1.2, pp. 546–547; Section 5(ii), Theorem 5.1, p. 554.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/CompactlyGeneratedSpace.lean), TopologicalSpace.compactlyGenerated lines 59–70; eq_compactlyGenerated lines 95–102; UCompactlyGeneratedSpace.isOpen lines 164–169.
