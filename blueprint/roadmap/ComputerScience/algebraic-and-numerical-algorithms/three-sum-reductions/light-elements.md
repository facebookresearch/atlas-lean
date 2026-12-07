# Light elements

For a finite set $S$ of integers and a natural number $M$, the light
elements of $S$ for $M$ are the elements of $S$ that are not heavy for $M$ (`heavyElements`): the
elements $s \in S$ such that no element $t \in S$ with $t \ne s$ satisfies $t \equiv s \pmod{M}$.
For the hash function $x \mapsto x \bmod M$ they are the elements that Chan and He call good for
the threshold $t = 0$, those whose bucket holds no other element.

## Sources

- T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in Algorithms (SOSA), 2020, Lemma 2.4 and Section 3, Case II (p. 3).
