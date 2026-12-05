# Total certificate failures in a kinetic tournament

For distinct affine trajectories in a kinetic tournament with $n$ leaves, the number of certificate failures over the motion is $O(n\log n)$, and the number of certificate refreshes after initialization is also $O(n\log n)$. These counts are not running times for operations of the event queue.

**Derived finite counts.** Put $h=\lceil\log_2 n\rceil$. At a failure at a node with $k$ descendant leaves, the two child winners cross and the node's own winner changes. A change of winner within one child may instead be propagated to the node without a failure of the node's comparison. The node's stored winner follows the upper envelope of its $k$ trajectories, so it changes at most $k-1$ times, which bounds the number of failures there as well. At one depth the sets of leaves of the subtrees are disjoint, and their total size is at most $n$. Summing over the at most $h$ internal depths bounds the total number of winner changes, and hence failures, at internal nodes by $nh$.

A refresh after initialization is charged either to the failure at its own node or to a winner change at one of its two children. A child has at most one parent, and a leaf never changes its identity. Thus there are at most $nh$ charges of each type, giving at most $2nh$ refreshes after initialization. Initialization takes a further $n-1$ refreshes, one per internal node. This is the divide-and-conquer view of the tournament: each comparison over time decides which child envelope determines the parent envelope.

## Depends on

- [Kinetic tournament for affine trajectories](kinetic-tournament.md)

## Proof depends on

- [An upper envelope of affine functions has at most one piece per input](affine-upper-envelope-piece-bound.md)
- [Valid tournament certificates determine the subtree winners](kinetic-tournament-winner-invariant.md)
- [One kinetic tournament failure is repaired along one path](kinetic-tournament-path-repair.md)
- [Kinetic tournament certificates are compact and local](kinetic-tournament-certificate-locality.md): the tree-height bound.

## Sources

- [L. J. Guibas, "Kinetic data structures: a state of the art report", in P. K. Agarwal, L. E. Kavraki and M. T. Mason (eds.), *Robotics: The Algorithmic Perspective* (WAFR 1998), A K Peters, 1998, pp. 201–220](https://doi.org/10.1201/9781439863886-22): Section 5 ("An example KDS"): the kinetic tournament, its $\Theta(n)$ certificates, $O(\log n)$ update cost and locality, the correspondence with divide-and-conquer upper envelope computation and the $O(n \log n)$ event bound for constant-velocity motion
- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6): Section 1, recalling that the kinetic tournament processes $O(n \log n)$ events for $n$ numbers changing as linear functions of time
- [L. J. Guibas, "Kinetic data structures: a state of the art report", in P. K. Agarwal, L. E. Kavraki and M. T. Mason (eds.), *Robotics: The Algorithmic Perspective* (WAFR 1998), A K Peters, 1998 — readable copy](http://graphics.stanford.edu/courses/cs268-16-fall/Notes/g-kds.pdf)
- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003, authors' preprint — readable copy](https://pageperso.lis-lab.fr/~guilherme.fonseca/kh.pdf)
- [J. Basch, L. J. Guibas and J. Hershberger, "Data Structures for Mobile Data", *Journal of Algorithms* 31(1):1–28, 1999](https://doi.org/10.1006/jagm.1998.0988), §1.1: the counts of failures and reschedulings are proportional to the size of the divide-and-conquer computation of the envelope.
