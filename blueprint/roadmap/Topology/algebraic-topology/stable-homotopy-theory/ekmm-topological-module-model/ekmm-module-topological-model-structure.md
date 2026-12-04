# The topological model structure on EKMM R-modules

For an EKMM $S$-algebra $R$, $\mathscr M_R$ is a topological model category. Weak equivalences are those of the underlying spectra. A map is a q-cofibration exactly when it is a retract of a relative cell $R$-module. The q-fibrations are detected through the right adjoint used by the free module construction; in the $S$-module case, they are precisely the maps $M\to N$ for which $F_{\mathcal L}(S,M)\to F_{\mathcal L}(S,N)$ is a Serre fibration of spectra. The naive forgetful functor is not substituted for this detector.

## Proof sketch

Construct model factorizations with the free sphere and cone module generators. The source's compactness and cofibration hypotheses make the cell attachments and sequential colimits valid. The lifting characterization identifies q-cofibrations with retracts of relative cell modules. The topological tensor/mapping adjunction converts pushout-product lifting into the mapping-space Serre-fibration axiom. Transport through the counital/unital mirror equivalence gives the stated $S$-module fibration detector.

## Depends on

- [Ekmm r module category](ekmm-r-module-category.md)
- [Ekmm module topological enrichment](ekmm-module-topological-enrichment.md)
- [Ekmm module tensor cotensor](ekmm-module-tensor-cotensor.md)
- [Topological model category](../../../../CategoryTheory/enriched-categories/topological-categories/topological-model-category.md)

## Expansion

Add the actual free sphere/cone module adjunction, compact-smallness, relative-cell factorization, counital/unital mirror equivalence and tensor-lifting arguments used by VII Section 5. This is the source-exact model theorem, not a closed proof DAG before those constructions are represented.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS, 1997. — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), VII Theorem 4.6, Corollary 4.8 and Theorem 4.15, pp. 142–144; proofs in Section 5, pp. 144–148.
