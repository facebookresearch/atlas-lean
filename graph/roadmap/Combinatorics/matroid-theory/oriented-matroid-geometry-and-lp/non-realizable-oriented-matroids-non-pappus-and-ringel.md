# Non-realizable oriented matroids: non-Pappus and Ringel's nine-line arrangement

Not every finite simple oriented matroid is realizable over $\mathbb{R}$: in rank $3$ on nine elements, both the non-Pappus oriented matroid and Ringel's uniform nine-pseudoline arrangement define simple oriented matroids with empty realization space.

There exist finite simple rank-3 oriented matroids on a 9-element ground set $E = \{1, \dots, 9\}$ that are not [realizable over $\mathbb{R}$](realizable-oriented-matroids-and-hyperplane-arrangements.md):

1. (**Non-Pappus oriented matroid**) Take the Pappus configuration of nine points and nine 3-point lines in $\mathbb{R}\mathbb{P}^2$, and remove one of the nine collinearity triples by bending one pseudoline locally across one triple intersection in the dual arrangement so that this triple becomes a small triangle while the other eight triple intersections remain intact. The resulting signed [pseudosphere arrangement](pseudosphere-arrangements.md) in $S^2$ defines a simple rank-3 oriented matroid $M_{\mathrm{NP}}$ on $9$ elements whose underlying matroid is the non-Pappus matroid. Its realization space $\mathcal{R}(M_{\mathrm{NP}})$ is empty, because Pappus's hexagon theorem forces the ninth triple to be collinear in every realization over $\mathbb{R}$.

2. (**Ringel's uniform 9-element oriented matroid**) There exists a suitable perturbation of the remaining eight triple intersections of $M_{\mathrm{NP}}$ into small triangles with suitably chosen orientations (Ringel's 1956 non-stretchable arrangement of $9$ pseudolines in $\mathbb{R}\mathbb{P}^2$) that yields a **uniform** rank-3 oriented matroid $R(9)$ on $9$ elements (with underlying matroid $U_{3,9}$) whose realization space $\mathcal{R}(R(9))$ is empty, even though $U_{3,9}$ itself is representable over $\mathbb{R}$.

## Depends on

- [Realizable oriented matroids, hyperplane arrangements, and realization spaces](realizable-oriented-matroids-and-hyperplane-arrangements.md)
- [Pseudosphere arrangements](pseudosphere-arrangements.md)
- [Chirotope and Grassmann–Plücker axioms](../oriented-matroid-axioms-and-duality/chirotope-and-grassmann-plucker-axioms.md)

## Proof depends on

- [Realizable oriented matroids, hyperplane arrangements, and realization spaces](realizable-oriented-matroids-and-hyperplane-arrangements.md)
- [Folkman–Lawrence topological representation theorem](folkman-lawrence-topological-representation.md)

## Sources

- Gerhard Ringel, "Teilungen der Ebene durch Geraden oder topologische Geraden", *Mathematische Zeitschrift* 64(1) (1956), 79–102, <https://doi.org/10.1007/BF01166556>.
- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§1.5 and 8.3, Theorem 8.3.2, <https://doi.org/10.1017/CBO9780511586507>.
