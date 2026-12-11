# A closed operator commutes with integration of graph-continuous paths

Let $A:D(A)\subset H\to H$ be a closed linear operator on a Hilbert space, and let $T>0$. Suppose $v(t)\in D(A)$ for $0\le t\le T$ and both $t\mapsto v(t)$ and $t\mapsto Av(t)$ are norm-continuous. Then the time integral belongs to $D(A)$ and satisfies

$$
 A\!\left(\int_0^T v(t)\,dt\right)=\int_0^T Av(t)\,dt.
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Closedness of a partial linear map](../../../../operator-theory/spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Mesh of a partition](../../../../real-functions/integration/riemann-integral/mesh.md)

## Expansion

Attach norm convergence of the Riemann sums of both continuous Hilbert-valued paths as the partition mesh tends to zero, as used in the proof of Driver’s Corollary 44.18, p. 941.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=165), UC San Diego lecture notes, June 9, 2003, §44.1, Corollary 44.18, printed p. 940 and its proof on p. 941.
