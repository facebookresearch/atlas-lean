# Almost every choice function needs N − 1 rationales

For a finite set $X$ with $N$ elements, let $q_N$ be the number of choice functions $c$ on the nonempty subsets of $X$ with [rationalization number](rationalization-by-multiple-rationales.md) $r(c) < N - 1$, divided by the number of all choice functions on the nonempty subsets of $X$. Then $q_N \to 0$ as $N \to \infty$.

The proof first shows that a minimal RMR can be chosen with pairwise distinct top elements (an order sharing its top element with another can have that element moved to the bottom), and then bounds the number of choice functions admitting an RMR with at most $N - 2$ orders by bounding, for each triple $(a, b, T)$ with $a \ne b$ and $|T| \le (N-2)/2$, the proportion of choice functions that never choose $a$ from a superset of $T \cup \{a, b\}$.

## Depends on

- [Rationalization by multiple rationales](rationalization-by-multiple-rationales.md)

## Proof depends on

None beyond the statement prerequisites: the source proof uses the definition of the rationalization number, the reordering of top elements described above, and elementary counting.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 2, Proposition 2, Lemma 0 and the proof of Proposition 2.
