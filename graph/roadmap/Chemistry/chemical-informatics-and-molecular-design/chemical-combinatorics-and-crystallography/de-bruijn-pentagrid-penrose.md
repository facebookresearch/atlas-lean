# de Bruijn Pentagrid Theorem for Penrose Tilings

Penrose rhombus tilings are exactly the duals of pentagrids whose five shifts sum to an integer, which shows they are non-periodic, lie on a projected slice of the five-dimensional integer lattice, and are repetitive.

Let $\zeta=e^{2\pi i/5}$ and identify $\mathbb{R}^2$ with $\mathbb{C}$. For real numbers $\gamma_0,\dots,\gamma_4$ the pentagrid is the union of the five families of lines $\{z\in\mathbb{C}:\operatorname{Re}(z\bar\zeta^{\,j})+\gamma_j\in\mathbb{Z}\}$, $j=0,\dots,4$. It is regular if no point lies on three of its lines. For $z$ not on any line put $K_j(z)=\lceil\operatorname{Re}(z\bar\zeta^{\,j})+\gamma_j\rceil$ and $f(z)=\sum_{j=0}^{4}K_j(z)\zeta^j$. A Penrose rhombus tiling is a tiling of the plane by unit-edge rhombi with angles $\pi/5,4\pi/5$ and $2\pi/5,3\pi/5$ obeying Penrose's arrow matching rules.

**Theorem.** Assume $\gamma_0+\cdots+\gamma_4\in\mathbb{Z}$.

1. If the pentagrid is regular, then $f$ is constant on each open mesh, and the points $f(z)$, joined whenever their meshes share an edge, are the vertices and edges of a Penrose rhombus tiling, with one rhombus for each intersection point of two grid lines.
2. Every Penrose rhombus tiling is obtained in this way from a regular pentagrid with $\sum_j\gamma_j\in\mathbb{Z}$, or as a limit of such tilings obtained from a singular pentagrid by resolving its multiple intersection points.
3. Consequently every Penrose rhombus tiling is non-periodic, its vertex set is the image under $k\mapsto\sum_jk_j\zeta^j$ of a slice of the lattice $\mathbb{Z}^5$ selected by a bounded window, and every finite patch of one Penrose rhombus tiling occurs, infinitely often, in every Penrose rhombus tiling.

## Context

Penrose tilings are the standard planar model of quasicrystals with fivefold symmetry, and de Bruijn's grid method connects them to cut-and-project sets, the framework used to describe the atomic positions and diffraction of real quasicrystals.

## Depends on

None.

## Proof depends on

None.

## Expansion

Duality maps each mesh of the grid to the vertex $f(z)$ and each crossing of lines of families $j$ and $l$ to the rhombus with edges $\zeta^j$ and $\zeta^l$, whose shape is thick or thin according to $l-j$ modulo 5; regularity ensures these rhombi fit edge to edge, and the condition $\sum_j\gamma_j\in\mathbb{Z}$ makes the index $\sum_jK_j(z)$ take values in a set of four consecutive integers, which encodes the arrow rules. Conversely, the ribbons (Conway worms) of a Penrose tiling form five families of non-crossing curves whose combinatorics is that of a pentagrid, and the matching rules force the shift condition. Non-periodicity follows because the ratio of thick to thin tiles in large regions is the golden ratio, which is irrational; repetitivity follows from the minimality of the irrational translation action on the window. Key sub-lemmas are the duality construction, the ribbon structure of Penrose tilings, the index-four-values lemma, and the frequency computation.

## Sources

- [N. G. de Bruijn, Algebraic theory of Penrose's non-periodic tilings of the plane I, II, Indagationes Mathematicae 43 (1981) 39-66](https://doi.org/10.1016/1385-7258%2881%2990016-0)
