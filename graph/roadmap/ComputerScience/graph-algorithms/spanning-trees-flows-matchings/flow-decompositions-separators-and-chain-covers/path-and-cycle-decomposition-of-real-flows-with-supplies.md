# Path and cycle decomposition of real flows with supplies

Let $V$ be a finite set and $A$ a set of directed arcs $(x,y)$ between distinct vertices of $V$. Both orientations may occur. For a nonnegative real flow $f:A\to[0,\infty)$ let

$$
b(x)=\sum_{y:(x,y)\in A} f(x,y)-\sum_{y:(y,x)\in A} f(y,x).
$$

Then $f$ is a finite sum of nonnegative multiples of the arc indicators of directed paths and directed cycles. A path has distinct vertices. A cycle is a nonempty closed directed walk with no repeated vertices apart from its two endpoints. The sum agrees with $f$ on each arc.

Each path starts at a vertex with $b>0$ and ends at one with $b<0$. At each vertex $x$, the total weight of paths starting there is $\max\{b(x),0\}$ and the total weight of paths ending there is $\max\{-b(x),0\}$. Empty sums are allowed.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Walk in an arc network as a list of arcs](../../../../GraphTheory/directed-graphs/walks-and-edge-volumes-in-arc-networks/is-arc-walk.md)
- [Directed paths](../../../../GraphTheory/directed-graphs/connectivity-of-directed-graphs/is-directed-path.md)
- [Closed directed walks](../../../../GraphTheory/directed-graphs/dichromatic-number/is-directed-cycle.md)
- [Directed cycle with a given number of vertices](../../../../GraphTheory/directed-graphs/directed-paths-and-girth/has-dir-cycle.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [Node balance of a walk's traversal counts](../../../../GraphTheory/directed-graphs/walks-and-edge-volumes-in-arc-networks/incidence-matrix-mul-vec-count.md): use the negative of the displayed balance for net outflow. A cycle contributes zero.
- [Incidence matrix times an arc vector is net inflow](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/incidence-mul-vec.md): relate the balance of the residual flow to its arc values, again reversing the net-inflow sign.
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md): decrease the number of positive arcs plus the number of vertices with nonzero balance.

## Sources

- MIT OpenCourseWare, *Network Optimization*, 15.082J, Fall 2010, lecture of 21 September, [slides 6–11](https://ocw.mit.edu/courses/15-082j-network-optimization-fall-2010/0911d1fe02b68af5127a53657f25b5a8_MIT15_082JF10_lec04.pdf#page=6) for arc sums, endpoint balances and the sign convention; [slides 12–16](https://ocw.mit.edu/courses/15-082j-network-optimization-fall-2010/0911d1fe02b68af5127a53657f25b5a8_MIT15_082JF10_lec04.pdf#page=12) for the decomposition algorithm, its termination and the Flow Decomposition Theorem. A deficit in the lecture is positive net outflow here, and an excess is negative net outflow.
