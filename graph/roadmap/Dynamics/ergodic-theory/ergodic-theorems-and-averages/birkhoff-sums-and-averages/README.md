# Birkhoff sums and averages

Let $f:X→X$ and let $g$ take values in an additive commutative monoid. The length-$n$ Birkhoff sum starting at $x$ adds the values of $g$ at $x,f(x),…,f^{n-1}(x)$, with value zero for $n=0$.

Over a division semiring acting on the target, the average scales this sum by the inverse of the scalar represented by $n$; the pinned average construction appears below.

## Idea

The sum records time spent by one orbit rather than an average over all starting points. For an indicator taking values in the natural numbers, it counts visits to its set.

## Statements

- [Summing an observable along an orbit](summing-an-observable-along-an-orbit.md) — `birkhoffSum`.

## In Mathlib

- [`Mathlib/Dynamics/BirkhoffSum/Average`: normalisation of the sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/BirkhoffSum/Average.lean#L46 "birkhoffAverage")
