# The next matrix moment and the dimension of a unitary realization

Let $E$ be a nonzero finite-dimensional complex Hilbert space. A record consists of operators $R_0=I_E,R_1,\ldots,R_N$ on this same labeled space, $N\ge0$. A realization is an isometry $V:E\to\mathcal H$ and a unitary $U$ on $\mathcal H$ such that $V^*U^jV=R_j$ for $0\le j\le N$. The matrices need not commute. Put $R_{-j}=R_j^*$ and form

$$T_N=(R_{j-i})_{0\le i,j\le N}.$$

The record is realizable exactly when $T_N\succeq0$. Its least ambient dimension is $d_N=\operatorname{rank}T_N$. Write $d_{-1}=0$ and $k=d_N-d_{N-1}$. The following formula gives the **entire** set of possible $R_{N+1}$, even for a singular $T_N$.

Build vectors in blocks: take $\mathcal H_N=\operatorname{ran}T_N^{1/2}$ and maps $W_j:E\to\mathcal H_N$ given by $W_jx=T_N^{1/2}(0,\ldots,x,\ldots,0)$, with $x$ in position $j$. Let $D$ be the span of the images of $W_0,\ldots,W_{N-1}$, let $R$ be the span for $W_1,\ldots,W_N$, and let $S:D\to R$ be the shift $W_jx\mapsto W_{j+1}x$. Both spans are zero when $N=0$. In $\mathcal H_N$ put $A=D^\perp$, $B=R^\perp$; both have dimension $k$. Write $P_D,P_R$ for the corresponding projections **onto $D,R$**, and set

$$L=(I-P_D)W_N:E\to A,\qquad K=(I-P_R)W_0:E\to B,\qquad Z_0=W_0^* S P_D W_N.$$

Then the exact next-moment set is the affine image of an operator norm ball:

$$Z=R_{N+1}=Z_0+K^*CL,\qquad C:A\to B,\quad \|C\|\le1.$$

Each $Z$ in this set has **one** such parameter $C$. It costs exactly $\operatorname{rank}(I_A-C^*C)$ additional dimensions: the least dimension with this next moment imposed is

$$d_{N+1}=d_N+\operatorname{rank}(I_A-C^*C).$$

In particular a dimension budget $d_N+h$ permits exactly those parameters with defect rank at most $h$. Extreme points of the next-moment set are exactly the no-increase choices; they correspond to unitaries $A\to B$. Each extreme choice forces every subsequent moment, even if the ambient dimension is unconstrained. The original record alone forces its whole continuation precisely when it is *flat*, i.e. $k=0$. Two minimum-dimensional realizations are regarded as equivalent only if an ambient unitary intertwines their unitaries and carries one labeled isometry $V$ to the other. Their equivalence classes are in bijection with the unitaries $A\to B$.

## Depends on

- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): the orthogonal complements $A=D^\perp$, $B=R^\perp$ taken inside $\mathcal H_N$ and the projections $P_D,P_R$.
- [Positive operator on a real or complex inner product space](../../operator-theory/bounded-operators/positive-operator-hilbert.md): the condition $T_N\succeq0$ says that $T_N$ is a positive operator on $E^{N+1}$.
- [Positive elements are the squares of positive elements](../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md): a positive $T_N$ has a nonnegative square root $T_N^{1/2}$, which defines $\mathcal H_N$ and the maps $W_j$.
- [Positive square roots are unique](../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md): that nonnegative square root is unique, so $\mathcal H_N$ and $W_j$ are well defined.

## Proof depends on

- [Singular value decomposition of a complex matrix](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md): singular values of a contraction $C:A\to B$.

## Expansion

A good expansion links:

- Gram realization: for a positive block matrix $T_N$, the columns $W_j$ of $T_N^{1/2}$ satisfy $W_i^*W_j=R_{j-i}$, and $\operatorname{rank}X=\operatorname{rank}X^*X$ for every linear map $X$.
- Two families of vectors with equal Gram matrices are related by a unique isometry between their spans.
- The extreme points of the closed unit ball of operators between two complex spaces of the same finite dimension are the unitaries.
- The defect embedding $a\mapsto(Ca,(I-C^*C)^{1/2}a)$ of a contraction $C$ is an isometry.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=38), AMS Graduate Studies in Mathematics 157 (2014), §0.3: proving Cauchy–Schwarz for a nonnegative sesquilinear form is posed as an exercise in Problem 0.24, (0.56), printed p. 26. Section 1.3, (1.29), printed p. 50, gives the idempotence and self-adjointness of the orthogonal projection.

The main result is derived here.
