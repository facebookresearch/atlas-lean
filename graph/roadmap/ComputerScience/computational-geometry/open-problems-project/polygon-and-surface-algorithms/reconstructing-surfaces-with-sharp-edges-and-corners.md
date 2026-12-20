# Reconstructing surfaces with sharp edges and corners from samples

**Question as posed (TOPP 26).** Given a sufficiently dense sample of points on a surface in $\mathbb{R}^3$ (an $\varepsilon$-sample, in the sense of [local feature size and ε-samples](local-feature-size-and-epsilon-samples.md)), reconstruct a surface [homeomorphic](../../../../Topology/topological-spaces/homeomorphism.md) to the original.

For smooth closed surfaces, see [the Cocone algorithm reconstructs smooth closed surfaces up to homeomorphism](the-cocone-algorithm-reconstructs-smooth-closed-surfaces.md).

## Remarks

The source's claims beyond the statement above. The Open Problems Project, problem 26, at revision e82a6ed: "This has recently been accomplished for smooth surfaces [acdl-sahsr-00], but remains open for surfaces with sharp edges and corners." (Partial and Related Results.) "Open." (Status/Conjectures.) Amenta and Bern: "Can the crust be extended to inputs with creases and corners, such as machine parts?" (Section 7, p. 503.) Amenta, Choi, Dey and Leekha, among the goals that remain: "to correctly reconstruct surfaces with sharp edges and corners" (Section 7, p. 221). Dey's survey: "Design an algorithm that reconstructs nonsmooth surfaces under reasonable sampling conditions." (Open problem 1 at the end of Section 35.2, p. 931.)

## Depends on

- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [Local feature size and ε-samples of a surface](local-feature-size-and-epsilon-samples.md)

## Proof depends on

None.

## Expansion

A complete expansion adds a class of surfaces with sharp edges and corners, and a sampling condition near them, as statement prerequisites. Specify the class of surfaces and the sampling condition near edges and corners, from a source that poses the question with them. The sources above give neither, and the $\varepsilon$-sample condition cannot serve unchanged: Dey's survey notes that "it is not clear what would be a reasonable definition of dense samples for general shapes that are nonsmooth or nonmanifold. The $\epsilon$-sampling condition would require infinite sampling in these cases." (opening of Section 35.3, pp. 931–932)

## Sources

- *The Open Problems Project*, problem 26, "Surface Reconstruction", numbered source file [Problems/P.000026](https://github.com/edemaine/topp/blob/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems/P.000026) at revision e82a6ed, also at <https://topp.openproblem.net/p26>: the statement, its origin with Amenta and Bern, its status ("Open.") and its partial results, open for surfaces with sharp edges and corners.
- J. S. B. Mitchell and J. O'Rourke, "Computational geometry column 42", *International Journal of Computational Geometry & Applications* 11 (2001), 573–582, problem 26; read in the version at <https://arxiv.org/abs/cs/0108021v1>.
- N. Amenta and M. Bern, "Surface reconstruction by Voronoi filtering", *Discrete & Computational Geometry* 22 (1999), 481–504, <https://doi.org/10.1007/PL00009475>: Section 7, the question on creases and corners, p. 503.
- N. Amenta, S. Choi, T. K. Dey and N. Leekha, "A simple algorithm for homeomorphic surface reconstruction", *Proceedings of the 16th Annual Symposium on Computational Geometry*, ACM, 2000, 213–222, <https://doi.org/10.1145/336154.336207>: Section 7, the goals that remain, p. 221.
- T. K. Dey, "Curve and surface reconstruction", Chapter 35 of *Handbook of Discrete and Computational Geometry*, 3rd edition, J. E. Goodman, J. O'Rourke and C. D. Tóth (editors), CRC Press, 2017; read in the preliminary version dated July 19, 2017, <http://www.csun.edu/~ctoth/Handbook/chap35.pdf>: open problem 1 at the end of Section 35.2, p. 931, and the opening of Section 35.3, pp. 931–932.
