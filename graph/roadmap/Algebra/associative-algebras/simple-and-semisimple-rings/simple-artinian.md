# A simple Artinian ring is a full matrix ring

Suppose $R$ is a nonzero associative ring with identity whose only two-sided ideals
are $0$ and $R$. Assume $R$ is left Artinian: every descending chain of left ideals
stabilizes. There are a division ring $D$ and an integer $n\geq1$ such that

$$
R\cong M_n(D)
$$

as rings with identity, where $M_n(D)$ is the ring of all $n$-by-$n$ matrices over $D$.

## Sources

- The Stacks Project Authors, [Tag 0747](https://stacks.math.columbia.edu/tag/0747), *Brauer Groups*, Wedderburn’s theorem for a simple finite-dimensional algebra over a field, [source revision 58aa52616ac4](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/brauer.tex).
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03 (August 6, 2020), Chapter IV, Theorem 1.17, pp. 124–125, for finite-dimensional simple algebras.
- Pinned formal statement: [IsSimpleRing.exists_ringEquiv_matrix_divisionRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean#L102 "IsSimpleRing.exists_ringEquiv_matrix_divisionRing").
