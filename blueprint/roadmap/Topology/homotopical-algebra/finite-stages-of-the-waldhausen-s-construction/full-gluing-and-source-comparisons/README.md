# Full gluing and source-stage comparisons

These pages supply the proof and model-comparison inputs needed to turn interval diagrams into the full Waldhausen S-construction. Cofibrations use relative pushout conditions, rather than pointwise conditions alone. A source stage has the chosen zero on its diagonal; a zero-object diagonal stage only requires each diagonal object to be zero.

For $[n]=\{0<1<\cdots<n\}$, the interval category $\operatorname{Ar}[n]$ has objects $(i,j)$ with $i\le j$ and the commuting-square morphisms of the ordinal. A source stage is a functor $A:\operatorname{Ar}[n]\to\mathcal C$ with $A_{ii}=0$ and, for every $i\le j\le k$, a cofibration $A_{ij}\to A_{ik}$ and a pushout square with lower-left object $A_{jj}=0$ and lower-right object $A_{jk}$. The zero-object diagonal variant replaces the equality $A_{ii}=0$ by the condition that $A_{ii}$ is a zero object. Morphisms in either category are natural transformations.

## Statements

- [Successive and interval relative cofibration criteria agree](relative-cofibration-criterion.md)
- [Zero-row weak equivalences detect all S-subquotients](zero-row-weak-equivalence-criterion.md)
- [IsZero stage diagonals can be normalized to chosen zero](strict-diagonal-normalization.md)
- [Strict-zero stages and IsZero stages have equivalent categories](strict-stage-inclusion-equivalence.md)

## Remaining construction frontier

The full construction requires composition and cobase change for relative stage cofibrations, exactness of subquotient and simplex restriction functors, inherited gluing, and compatibility of strict-stage inclusions with the simplicial structure. Space-level additivity and the positive Omega-spectrum delooping theorem retain their own construction and proof inputs.

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, Lecture Notes in Mathematics 1126, Springer (1985), pp320–330 — [published chapter](https://doi.org/10.1007/BFb0074449), §§1.1–1.3.
- C. A. Weibel, *The K-book*, Graduate Studies in Mathematics 145, AMS (2013), II§9 and IV§8 — [book](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
