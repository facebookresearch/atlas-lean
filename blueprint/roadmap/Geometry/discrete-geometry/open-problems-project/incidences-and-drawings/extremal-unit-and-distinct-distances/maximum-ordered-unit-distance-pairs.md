# Maximum number of ordered unit-distance pairs

Let $P$ be a set of $n$ distinct points of Euclidean $\mathbb R^d$, with $n\ge 0$ and $d\ge 1$. Put

$$
f_d(P)=\#\{(u,v)\in P\times P:\|u-v\|_2=1\},\qquad
f_d(n)=\max_{|P|=n}f_d(P).
$$

TOPP 39 asks for upper and lower bounds on $f_d(n)$, particularly when $d=2$ or $d=3$.

## Depends on

- [Number of unit distances](../../../part-01/distinct-and-unit-distances/unit-dist-num.md): this is the unordered count. Each unit-distance pair contributes two orientations to $f_d(P)$.

## Proof depends on

The question does not assume any particular bound.

## Expansion

Keep the ambient dimension and the counting convention explicit for each bound. The [planar unit-distance upper bound](../../../part-01/distinct-and-unit-distances/unit-distance-upper-bound.md) counts unordered pairs, so its bound for $f_2(n)$ has twice the constant. The [two-circle construction](unit-distance-pairs-from-two-orthogonal-circles.md) gives a separate lower bound in dimension four; it does not address the cases $d=2$ or $d=3$.

## Sources

- [The Open Problems Project, problem 39](https://topp.openproblem.net/p39), Statement and Partial and Related Results.
