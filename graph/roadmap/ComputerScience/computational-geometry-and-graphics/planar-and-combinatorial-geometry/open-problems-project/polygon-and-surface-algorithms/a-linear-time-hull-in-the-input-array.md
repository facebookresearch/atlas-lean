# A linear-time hull in the input array

**Question as posed (TOPP 36).** The $n$ vertices of a simple polygonal chain (or simple polygon) are stored in order in an array. The task is to rearrange the array in linear time and output $h$ so that the first $h$ entries are the convex-hull vertices in order. How much workspace beyond the array is needed: $O(\log n)$ words, or even $O(1)$?

**Published result.** For a closed simple chain (a simple polygon), Brönnimann and Chan give a linear-time algorithm using $O(1)$ extra space. For a general open simple chain, their linear-time construction uses $O(\log n)$ extra space. They suggest, without working out the details, that techniques from stable partition should reduce the open-chain bound to $O(1)$.

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/part-01/convex-hull-of-a-finite-planar-point-set.md)
- [Simple polygons](../../polygons-and-triangulations/part-03/simple-polygons.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Charge only memory outside the mutable input array, but require the hull vertices in boundary order in its initial segment.

## Sources

- [The Open Problems Project, problem 36](https://topp.openproblem.net/p36).
- [Space-efficient algorithms for computing the convex hull of a simple polygonal line in linear time](https://doi.org/10.1016/j.comgeo.2005.11.005).
- Brönnimann and Chan, [authors’ conference version](https://tmc.web.engr.illinois.edu/deque_latin.pdf), §2.2 for closed chains and §3.2 for the open-chain construction and suggested refinement.
