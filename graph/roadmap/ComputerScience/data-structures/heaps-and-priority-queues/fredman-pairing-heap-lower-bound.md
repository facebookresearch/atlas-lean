# Fredman: pairing heaps cannot match Fibonacci heaps

Fredman proved that in a restricted model of self-adjusting heaps without stored ranks that combine trees only by pairwise linking, including ordinary pairing heaps, decrease-key needs amortized time at least of order $\log\log n$ whenever insert and delete-min are logarithmic.

**Theorem (Fredman, 1999).** Consider heaps that maintain heap-ordered trees and change their structure only by linking two roots (making the root with larger key a child of the other), with an arbitrary data-independent choice of which pairs to link, and with decrease-key implemented by cutting the subtree of the decreased item and treating it as a new tree, as in pairing heaps and their generalizations. Only the linking structure retains comparison information; no auxiliary rank data are stored. In this model, if $\mathrm{Insert}$ and $\mathrm{DeleteMin}$ take $O(\log n)$ amortized time, then there are operation sequences on which $\mathrm{DecreaseKey}$ takes $\Omega(\log \log n)$ amortized time. In particular no such heap achieves the $O(1)$ amortized decrease-key of Fibonacci heaps.

## Expansion

Fredman models the information a heap retains as the set of comparisons recorded by its linking structure and shows, by an adversary that chooses decrease-key targets to destroy as much stored order information as possible, that cheap decrease-keys force later delete-mins to perform many links to rebuild order information. A potential-function argument charging lost order information to decrease-key operations converts this into the $\Omega(\log\log n)$ amortized bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Pairing heaps and the class of heaps combining trees by pairwise linking.
- Amortized analysis with potential functions.
- Adversary arguments measuring retained comparison information.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. L. Fredman, “On the efficiency of pairing heaps and related data structures”, *Journal of the ACM* 46(4) (1999), 473–501, [doi:10.1145/320211.320214](https://doi.org/10.1145/320211.320214) (main lower bound theorem, stated in Section 1).
