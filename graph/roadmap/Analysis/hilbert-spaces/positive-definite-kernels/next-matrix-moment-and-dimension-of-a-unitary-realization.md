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

- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): orthogonal complements and projections are taken inside the computed Gram space unless a larger realization is explicitly specified. The two complements $A$ and $B$ measure what is missing from the early and late column spans respectively. They need not be the same subspace.

## Proof depends on

- [Feature map of a positive-definite kernel](exists-feature-map-of-is-pos-def-kernel.md): use the feature-space construction for these complex matrix blocks. In any realization the columns $U^jV$ have pairwise inner-product operators $(U^iV)^*U^jV=R_{j-i}$, so their Gram matrix must be positive. Conversely if $T_N\succeq0$ the displayed square-root columns satisfy $W_i^*W_j=R_{j-i}$. Equivalently this is $E^{N+1}$ with the sesquilinear form induced by $T_N$, modulo its null vectors; a null vector pairs to zero by Cauchy–Schwarz for a nonnegative form. The columns span all of $\mathcal H_N$, $W_0$ is an isometry, and the Gram equalities identify $\mathcal H_N$ isometrically with the column span in any realization: send each $W_jx$ to $U^jVx$ and use equality of the squared norms of every sum to make this well defined. Thus $d_N$ is a lower bound.

The shift $S$ preserves the norm of every linear combination of early columns, since both consecutive $N$-by-$N$ block Gram matrices are exactly $T_{N-1}$. Hence relations shift to relations, $S$ is well defined and is unitary from $D$ onto $R$. This proves the dimension claims about $A,B$. Adjoin any unitary $J:A\to B$ to $S$ to get $U_J=S\oplus J$ on $\mathcal H_N$, using $D\oplus A$ for its input and $R\oplus B$ for its output. Then $U_J^jW_0=W_j$ for $j\le N$, so $(U_J,W_0)$ realizes the record in exactly $d_N$ dimensions. Any minimum-dimensional realization is of this form in the canonical identification, because its column span is the whole space. In comparing two such canonical realizations an intertwiner respecting the marking must fix all the columns $W_j$ pointwise and is therefore the identity. Consequently different $J$ really do give different marked realizations.
- [Inner products of features form a positive-definite kernel](is-pos-def-kernel-of-eq-inner.md): the Gram interpretation also controls what can be observed one step later. Embed the canonical column span in any realization as above. On $D$ its unitary must be $S$, and on $A$ it maps isometrically into $R^\perp$ in the **ambient** space. The component of that latter map in $\mathcal H_N$ therefore lands in $B$ and is some contraction $C:A\to B$. Taking the inner product of $UW_N$ with $W_0$ gives $Z_0+K^*CL$. The input residual map $L$ is onto $A$ because $D+W_NE=\mathcal H_N$; likewise $K$ is onto $B$ because $R+W_0E=\mathcal H_N$. Thus $K^*$ is injective and two parameters with the same $K^*CL$ must agree. In particular one can test a proposed $Z$ by linear equations: $Z-Z_0$ must kill $\ker L$ and take values in $\operatorname{ran}K^*$. If it does, define $C(Lx)$ as the unique preimage of $(Z-Z_0)x$ under $K^*:B\to E$, and test its norm. This works without inverting any singular Toeplitz matrix.

Write the part of $U|_A$ perpendicular to $\mathcal H_N$ as $Y$. Isometry forces $Y^*Y=I_A-C^*C$, so the ambient complement has dimension at least the rank of this defect. Conversely put $D_C=(I_A-C^*C)^{1/2}$, $G=\operatorname{ran}D_C$ and take $\mathcal H_N\oplus G$. On the input subspace $\mathcal H_N$ prescribe the isometry

$$d+a\longmapsto (Sd+Ca,D_Ca),\qquad d\in D,\ a\in A.$$

It preserves norms because $R\perp B$ and $C^*C+D_C^2=I_A$. Extend it to a unitary of the enlarged space by choosing any unitary between the orthogonal complements of its domain and image, which have the same finite dimension. This realizes $Z$ with exactly the stated extra dimension. Directly, the extra column $UW_N$ contributes $YL(E)=Y(A)$ modulo $\mathcal H_N$; its dimension is the same defect rank. Hence the rank of the extended Toeplitz matrix agrees with the dimension formula independently of how the complementary unitary is chosen.

Finally the affine parametrization is injective and onto, hence preserves and reflects extreme points in the ordinary real convex sense. For equal finite-dimensional spaces, a unitary $C$ cannot be the midpoint of two distinct contractions: on each unit vector equality in the triangle inequality at a unit-length midpoint forces both images to equal its image. Conversely in a singular value decomposition of a nonunitary contraction at least one singular value $s<1$ occurs. In that diagonal coordinate replace $s$ by $s+\eta$ and $s-\eta$, choosing $0<\eta<1-s$; both new diagonal matrices are contractions, even if one entry becomes negative. Transport them back by the two singular-vector bases to get distinct contractions averaging to $C$. Thus precisely the unitary choices are extreme. At any such choice $Y^*Y=0$, so $U$ maps $\mathcal H_N$ onto itself as $S\oplus C$ and the subspace reduces $U$. All later compressions are $W_0^*(S\oplus C)^j W_0$. Any extra orthogonal summand is invisible. When $k=0$ the sole parameter on the zero spaces is unitary and this forcing already holds for the original record. If $k>0$, a unitary $J:A\to B$ and its negative give distinct next moments by injectivity, so the original record does not force the future. Applying this flat-prefix criterion to an extended prefix also shows that any nonextreme choice still admits distinct continuations. At $N=0$ the formula specializes to the entire contraction ball for $R_1$ with dimension cost $\operatorname{rank}(I-R_1^*R_1)$, after identifying the copies of $E$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=38), AMS Graduate Studies in Mathematics 157 (2014), §0.3: proving Cauchy–Schwarz for a nonnegative sesquilinear form is posed as an exercise in Problem 0.24, (0.56), printed p. 26. Section 1.3, (1.29), printed p. 50, gives the idempotence and self-adjointness of the orthogonal projection. The matrix-moment extension formula, uniqueness of its parameter, realization dimensions, extreme-point forcing and flatness criterion are deductions here.
