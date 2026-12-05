# Planar $k$-sets and dual levels

Let $P\subset\mathbb R^2$ be a finite set of $n$ points. Use [point–line duality](../../../../ComputerScience/computational-geometry/arrangements-and-duality/point-line-duality.md): a primal point $p=(p_x,p_y)$ gives the dual line $p^*:y=p_x x-p_y$, and a primal line $y=sx+b$ gives the dual point $q=(s,-b)$. Every $k$-set has a nonvertical witness avoiding $P$. For such a witness, the points strictly above the primal line are exactly those whose dual lines lie strictly below $q$, and the points strictly below the primal line give the complementary set of dual lines. Conversely, every point off the dual arrangement yields this pair of primal subsets. An upper-side $k$-set therefore comes from a dual point with $k$ lines below; a lower-side $k$-set comes from one with $n-k$ lines below. These two families of subsets are not asserted to be disjoint.

To index the boundaries, let $h_i(s)$ be the $i$th smallest height of the $n$ dual lines at abscissa $s$, counting tied heights with multiplicity. Put $h_0(s)=-\infty$ and $h_{n+1}(s)=+\infty$. A dual point $(s,t)$ is off the lines and has exactly $j$ lines strictly below it if and only if $h_j(s)<t<h_{j+1}(s)$, for $0\le j\le n$. In a zero-based convention from below, level $L_i$ is the graph of $h_{i+1}$ for $0\le i<n$: along its open edges exactly $i$ lines are strictly below. Thus for $0<j<n$ the strict $j$-line region is between the level graphs $L_{j-1}$ and $L_j$ wherever the gap is nonempty. The exterior gaps have only one finite boundary when $n>0$, and when $n=0$ the zero-line region is the entire plane. A tie can close a gap and put a vertex on more than one level; the strict-region test does not assign that vertex to a cell.

## Depends on

- [Halfspace $k$-sets](halfspace-k-sets.md).
- [Arrangement of lines](../../../../ComputerScience/computational-geometry/arrangements-and-duality/arrangement-of-lines.md).
- [Point–line duality](../../../../ComputerScience/computational-geometry/arrangements-and-duality/point-line-duality.md).

## Proof depends on

- [Boundary-free witnesses for halfspace $k$-sets](boundary-free-witnesses-for-halfspace-k-sets.md).
- [Point–line duality reverses order and preserves incidence](../../../../ComputerScience/computational-geometry/arrangements-and-duality/point-line-duality-reverses-order-and-preserves-incidence.md).

## Proof outline

After shifting the threshold, all signed margins $a\cdot p-b'$ are nonzero. If the witness is vertical, replace $a=(a_x,0)$ by $(a_x,\lambda)$ with $\lambda\ne0$. For nonempty $P$, take $|\lambda|$ small enough that $|\lambda|\max_{p\in P}|p_y|<\min_{p\in P}|a\cdot p-b'|$. Thus no sign changes; when $P$ is empty there is no constraint. The resulting line has the form $y=sx+b$. The strict comparison is $p_y>sp_x+b$ if and only if $sp_x-p_y<-b$, and reversing the first inequality reverses the second. Sorting the line heights gives the strict gap test, even for parallel or concurrent lines.

## Sources

- [D. M. Mount, *CMSC 754: Computational Geometry*, Spring 2020](https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf), Lecture 6, pp. 41–42 (duality and order reversal), and Lecture 15, pp. 96–97 (levels and the two orientations of $k$-sets). Mount numbers levels from the top starting at one: his level $r$ is $L_{n-r}$ here. The strict gap formula is the order-statistic formulation of the comparison above.
