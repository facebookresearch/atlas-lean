# Sifted presheaf presentations and relative adjunctions

The presheaf construction uses small categories of elements, their finite coproducts, and the full pointwise Kan-extension adjunction. The target admits the stated small sifted colimits. The auxiliary opposite Yoneda embedding retains that colimit universe.

The relative-adjunction construction uses locally cocartesian categorical fibrations. Its fibres are categorical pullbacks. Coherent mapping-space fibres, a counit over the base, and base change provide the complete local criterion.

- Jacob Lurie, *Higher Topos Theory*, Princeton University Press, 2009, corrected author edition of 2 August 2012: Definitions 5.5.8.1 and 5.5.8.8; Lemma 5.1.5.3; Theorem 5.1.5.6; Lemma 5.3.5.7; Propositions 5.5.8.10 and 5.5.8.15; Corollary 2.2.5.4; Corollary 2.4.6.5; Propositions 2.4.4.2–2.4.4.3 and 5.2.4.2. [Checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf).
- Tom Bachmann and Marc Hoyois, *Norms in motivic homotopy theory*, Astérisque 425, 2021: §2.1, p. 11, and Appendix D; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), pp. 114–115.
- Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: `SSet.innerAnodyneExtensions.whiskerRight` and `SSet.instKanComplexObjIhom`, with their full source modules and compiled proof signatures checked. The first permits arbitrary product objects; the second permits an arbitrary simplicial source and a Kan target.

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), author edition of 18 September 2017, Remark 7.3.2.4 and Proposition 7.3.2.5, pp. 1290–1291, for arbitrary base change of a relative adjunction in categorical-fibration models.
- Jacob Lurie, [*Derived Algebraic Geometry IX: Closed Immersions*](https://www.math.ias.edu/~lurie/papers/DAG-IX.pdf), Remark 2.4, p. 10, for siftedness from nonemptiness and binary coproducts, as a consequence of the published HTT cofinality theorem.
