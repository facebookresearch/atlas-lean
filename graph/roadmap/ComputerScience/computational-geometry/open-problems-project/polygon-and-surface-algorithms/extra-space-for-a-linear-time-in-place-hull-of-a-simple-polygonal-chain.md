# Extra space for a linear-time in-place hull of a simple polygonal chain

**Question (TOPP 36).** How much extra space does a linear-time [in-place convex-hull algorithm for a simple polygonal
chain](in-place-convex-hull-of-a-simple-polygonal-chain.md) need: is $O(\log n)$ extra storage enough, or even $O(1)$?

**Published result.** For a closed simple chain (a simple polygon), Brönnimann and Chan give a linear-time algorithm using $O(1)$ extra space. For a general open simple chain, their linear-time construction uses $O(\log n)$ extra space. They suggest, without working out the details, that techniques from stable partition should reduce the open-chain bound to $O(1)$.

## Depends on

- [In-place convex hull of a simple polygonal chain](in-place-convex-hull-of-a-simple-polygonal-chain.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed reads: "How much extra space is required to compute
the convex hull of a simple polygonal chain or simple polygon in linear time?" (Statement), and its status is "Solved"
(Status/Conjectures). Brönnimann and Chan "present a simple self-contained solution that uses $O(\log n)$ space, and
indicate how to improve it to $O(1)$ space with the same techniques used for stable partition", and add that "If the
points inside the convex hull can be discarded, then there is a truly simple solution that uses a single call to stable
partition" and that "If the polygonal line is closed, then the problem admits a very simple solution which does not call for
stable partitioning at all" (Abstract).

## Sources

- [The Open Problems Project, problem 36](https://topp.openproblem.net/p36), source file `Problems/P.000036` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures and Partial and Related Results.
- H. Brönnimann and T. M. Chan, "Space-efficient algorithms for computing the convex hull of a simple polygonal line in linear time", *Computational Geometry* 34(2) (2006), 75–82, <https://doi.org/10.1016/j.comgeo.2005.11.005>, and its conference version in *Proceedings of the 6th Latin American Symposium on Theoretical Informatics (LATIN 2004)*, Lecture Notes in Computer Science 2976, 162–171. The sections and page numbers are those of the authors' version at <https://tmc.web.engr.illinois.edu/deque_latin.pdf>, which was read: Abstract, Sec. 2.2 for closed chains and Sec. 3.2 for the open-chain construction and suggested refinement.
