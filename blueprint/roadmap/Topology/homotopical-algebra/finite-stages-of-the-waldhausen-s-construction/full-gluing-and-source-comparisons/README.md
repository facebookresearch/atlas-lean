# Full gluing and source-stage comparisons

These pages supply the proof and model-comparison inputs needed to turn interval diagrams into the full Waldhausen S-construction. Cofibrations use relative pushout conditions, rather than pointwise conditions alone. A source stage has the chosen zero on its diagonal; a zero-object diagonal stage only requires each diagonal object to be zero.

For $[n]=\{0<1<\cdots<n\}$, the interval category $\operatorname{Ar}[n]$ has objects $(i,j)$ with $i\le j$ and the commuting-square morphisms of the ordinal. A source stage is a functor $A:\operatorname{Ar}[n]\to\mathcal C$ with $A_{ii}=0$ and, for every $i\le j\le k$, a cofibration $A_{ij}\to A_{ik}$ and a pushout square with lower-left object $A_{jj}=0$ and lower-right object $A_{jk}$. The zero-object diagonal variant replaces the equality $A_{ii}=0$ by the condition that $A_{ii}$ is a zero object. Morphisms in either category are natural transformations.

## Statements

- [Successive and interval relative cofibration criteria agree](relative-cofibration-criterion.md)
- [Zero-row weak equivalences detect all S-subquotients](zero-row-weak-equivalence-criterion.md)
- [IsZero stage diagonals can be normalized to chosen zero](strict-diagonal-normalization.md)
- [Strict-zero stages and IsZero stages have equivalent categories](strict-stage-inclusion-equivalence.md)
- [Relative S-stage cofibrations are closed under composition](relative-cofibrations-compose.md)
- [Relative S-stage cofibrations admit stage pushouts](relative-stage-pushout.md)
- [Relative cofibrations induce cofibrations on subquotients](subquotient-cofibration-transfer.md)
- [Subquotient functors preserve relative stage pushouts](subquotient-pushout-comparison.md)
- [Full gluing is inherited by S-stages](s-stage-gluing.md)
- [S-stages carry the full Waldhausen structure](s-stage-full-waldhausen-structure.md)
- [Simplex reindexing is Waldhausen exact](simplex-reindexing-exact.md)
- [The S-construction is simplicial in full Waldhausen categories](simplicial-full-waldhausen-refinement.md)
- [Strict normalization respects relative cofibrations](normalization-cofibration-compatibility.md)
- [Strict and IsZero weak-equivalence subcategories agree](strict-stage-weak-category-equivalence.md)
- [Strict-stage inclusions commute with restriction](strict-inclusion-simplicial-compatibility.md)
- [Strict and IsZero S-stage nerves are levelwise equivalent](weak-stage-nerve-comparison.md)
- [Iterated S-stages inherit full gluing](iterated-s-stage-gluing.md)
- [Source and IsZero S-realizations agree](source-iszero-realization-comparison.md)

- [Rowwise homotopy equivalences induce a bisimplicial realization equivalence](bisimplicial-rowwise-realization-equivalence.md)

## Additivity and delooping frontier

Space-level additivity and the positive Omega-spectrum delooping theorem require their own construction and proof inputs beyond the stage structures and realization comparisons here. Spectrum structure maps also require a chosen zero-degree reduction: the zero-object diagonal convention permits several degree-zero stage objects. The comparisons above preserve the chosen-zero basepoint of their realizations.

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, Lecture Notes in Mathematics 1126, Springer (1985), pp320–330 — [published chapter](https://doi.org/10.1007/BFb0074449), §§1.1–1.3.
- C. A. Weibel, *The K-book*, Graduate Studies in Mathematics 145, AMS (2013), II§9 and IV§8 — [book](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
