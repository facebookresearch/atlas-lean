# The kinetic tournament maintains the maximum of linearly moving points

A balanced tournament tree certified by one comparison per internal node maintains the topmost of $n$ points moving on a line with constant velocities, processing $O(n \log n)$ events in total.

Let points $y_1, \dots, y_n$ move on the real line, $y_i(t) = a_i t + b_i$ for $t \ge t_0$, with no flight-plan updates and in general position (no three trajectories pass through a common point, and no two certificates fail at the same instant). The *kinetic tournament* places the points at the leaves of a balanced binary tree and stores at each internal node the *winner* of its subtree, the larger current value among the winners of its two children. Its certificates are the $n-1$ comparisons, one per internal node, between the winners of the two children; when such a comparison flips, the new winner is propagated upward. Then:

- **compact**: there are $n - 1$ certificates at all times;
- **local and responsive**: a point takes part in at most one certificate per level, so in $O(\log n)$ certificates, and an event changes winners only along one path toward the root, so $O(\log n)$ nodes and certificates are updated;
- **efficient**: the total number of events over $[t_0, \infty)$ is $O(n \log n)$. The certificate at a node whose subtree holds $k$ points fails only at breakpoints of the upper envelope of those $k$ lines, of which there are at most $k - 1$; the sizes of the subtrees on one level sum to at most $n$, so all levels together give at most $n \lceil \log_2 n \rceil$ events.

The number of external events, changes of the overall maximum, is at most $n - 1$, and $n - 1$ is attained by lines tangent to a parabola, each of which is topmost on an interval. Hence the ratio of events processed to the worst-case number of external events is $O(\log n)$: the tournament is efficient in the weak sense. The tournament is the kinetic form of divide-and-conquer computation of an upper envelope: the comparisons made over time at a node are those needed to merge the envelopes of its two children.

For comparison, a sorted list of the points processes up to $\binom{n}{2}$ events and is not efficient; a kinetic heap is also efficient, with a harder analysis.

## Depends on

- [Kinetic data structures: certificates, events and performance criteria](kinetic-data-structure-certificates-and-performance-criteria.md)

## Proof depends on

- [Lower envelopes of functions are Davenport–Schinzel sequences](../../computational-geometry/davenport-schinzel-sequences/lower-envelopes-of-functions-are-davenport-schinzel-sequences.md)
- [Davenport–Schinzel lengths of order one and two](../../computational-geometry/davenport-schinzel-sequences/davenport-schinzel-lengths-of-order-one-and-two.md)
- [Kinetic data structures: certificates, events and performance criteria](kinetic-data-structure-certificates-and-performance-criteria.md)

## Expansion

- Under general position, every failure of the certificate at an internal node is a breakpoint of the upper envelope of the lines in that node's subtree.
- The upper envelope of k lines has at most k pieces (negate the lines and apply the lower-envelope bound with s = 1, lambda_1(k) = k).
- Summation over the levels of a balanced binary tree: the subtree sizes on each level sum to at most n, with ceil(log2 n) internal levels.
- Lower-bound family: n lines tangent to a parabola give an upper envelope with n pieces, hence n - 1 external events.

## Sources

- [L. J. Guibas, "Kinetic data structures: a state of the art report", in P. K. Agarwal, L. E. Kavraki and M. T. Mason (eds.), *Robotics: The Algorithmic Perspective* (WAFR 1998), A K Peters, 1998, pp. 201–220](https://doi.org/10.1201/9781439863886-22): Section 5 ("An example KDS"): the kinetic tournament, its $\Theta(n)$ certificates, $O(\log n)$ update cost and locality, the correspondence with divide-and-conquer upper envelope computation and the $O(n \log n)$ event bound for constant-velocity motion
- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6): Section 1, recalling that the kinetic tournament processes $O(n \log n)$ events for $n$ numbers changing as linear functions of time
- [L. J. Guibas, "Kinetic data structures: a state of the art report", in P. K. Agarwal, L. E. Kavraki and M. T. Mason (eds.), *Robotics: The Algorithmic Perspective* (WAFR 1998), A K Peters, 1998 — readable copy](http://graphics.stanford.edu/courses/cs268-16-fall/Notes/g-kds.pdf)
- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003, authors' preprint — readable copy](https://pageperso.lis-lab.fr/~guilherme.fonseca/kh.pdf)
