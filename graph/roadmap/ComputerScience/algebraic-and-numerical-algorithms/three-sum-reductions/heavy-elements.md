# Heavy elements

For a finite set $S$ of integers and a natural number $M$, an element
$s \in S$ is heavy for $M$ if some element $t \in S$ with $t \ne s$ satisfies
$t \equiv s \pmod{M}$: the heavy elements are those whose residue class modulo $M$ meets $S$ in
at least two elements. For the hash function $x \mapsto x \bmod M$ they are the elements that
Chan and He's Lemma 2.4 calls bad for the threshold $t = 0$, those whose bucket holds some other
element. For $M = 0$, congruence modulo $0$ is equality, so no element is heavy.

## Sources

- T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in Algorithms (SOSA), 2020, Lemma 2.4 (p. 3).
