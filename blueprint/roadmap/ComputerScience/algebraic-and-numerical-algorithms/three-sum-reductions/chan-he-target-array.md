# Target array of a Chan-He node

For a finite set $R$ of integers, a natural number $M$ and
an integer $K$, this is the integer array of length $2M$, indexed by $0, \dots, 2M - 1$, whose
entry at $k$ is $-r$ for the light element $r$ of $R$ for $M$ (`lightElements`) with
$k = (-r) \bmod M$ or $k = (-r) \bmod M + M$ when there is one, and $4K$ otherwise. For $M \ge 1$,
$(-r) \bmod M$ is the remainder of $-r$ on division by $M$, in $\{0, \dots, M - 1\}$; for $M = 0$
the array is empty.

## Sources

- T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in Algorithms (SOSA), 2020, p. 2, where the overview of Pătraşcu's reduction places the negation of each element $x$ of the third set at the location $h(-x)$ of its array, and the proof of Lemma 2.3 (p. 3), by which $h(x) + h(y)$ is $h(x + y)$ or $h(x + y) + p$ for the hash function $h(x) = x \bmod p$.
