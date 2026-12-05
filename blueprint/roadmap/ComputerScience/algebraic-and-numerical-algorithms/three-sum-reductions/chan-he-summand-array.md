# Summand array of a Chan-He node

For a finite set $S$ of integers, a natural number $M$
and an integer $K$, this is the integer array of length $2M$, indexed by $0, \dots, 2M - 1$, whose
entry at $i$ is the light element $s$ of $S$ for $M$ (`lightElements`) with $s \bmod M = i$ when
there is one, and $K$ otherwise. For $M \ge 1$, $s \bmod M$ is the remainder of $s$ on division by
$M$, in $\{0, \dots, M - 1\}$; for $M = 0$ the array is empty.

## Sources

- T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in Algorithms (SOSA), 2020, p. 2, where the overview of Pătraşcu's reduction places each element $x$ of the first two sets at the location $h(x)$ of its array, and p. 3, where each instance picks out at most a single element from each bucket.
