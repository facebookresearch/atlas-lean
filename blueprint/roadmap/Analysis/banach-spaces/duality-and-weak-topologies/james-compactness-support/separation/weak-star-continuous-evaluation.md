# Weak star continuous linear forms are evaluations

For a real normed space \(E\), every real linear functional on \(E^{*}\) continuous for \(\sigma(E^{*},E)\) has the form \(f\)↦\(f(x)\) for some \(x\)∈\(E\).

## Proof outline

Continuity gives a finite evaluation neighborhood on which the form is bounded. It annihilates the intersection of those evaluation kernels, hence is their finite linear combination. Combine those evaluations into one vector.

## Depends on

- [Continuous dual of a topological module](../../../../../Topology/topological-modules/dual-space.md)
- [Weak-star topology on the continuous dual](../../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

- [Continuous linear forms for a weak family lie in its span](weak-family-continuity-span.md)

## Sources

- W. B. Moors, A Gentle Introduction to James’ Weak Compactness Theorem and Beyond, Methods of Functional Analysis and Topology 25 (2019), 35–83. [Source edition](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf). Lemma 2.7 and Proposition 2.8; Mathlib LinearMap.mem_span_iff_continuous
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/WeakDual.lean). `LinearMap.mem_span_iff_continuous`
