# Colliding pairs

For a finite set $S$ of integers and a natural number $M$, the colliding
pairs of $S$ modulo $M$ are the ordered pairs $(x, y)$ of elements of $S$ with $x \ne y$ and
$x \equiv y \pmod{M}$. Their number is the collision count $\mathrm{coll}(S, M)$: the sum, over
$x \in S$, of the number of elements of $S$ other than $x$ in the residue class of $x$ modulo $M$,
which Chan and He's Lemma 2.4 calls the size of the bucket of $x$ for the hash function
$x \mapsto x \bmod M$. For $M = 0$, congruence modulo $0$ is equality, so no pair collides.

## Sources

- T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in Algorithms (SOSA), 2020, Lemma 2.4 (p. 3).
