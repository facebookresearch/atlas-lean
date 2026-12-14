# Repetition identities for sequences and cycles

Let $A\in tR[[t]]$, with $R=\mathbb Q[u]$, be the marked series of a class with no size-zero objects, $u$ marking the number of components. Write $F_k$ for the simultaneous power substitution $t\mapsto t^k$, $u\mapsto u^k$ in a series $F$.

Let $S$ be the marked series of the nonempty lists over the class and $PS$ that of the [primitive](primitive-sequences-and-cycles.md) ones; let $C$ be the marked series of the cycles and $PC$ that of the primitive ones. Grouping each object with its primitive root gives

$$S = \sum_{k\ge1} PS_k, \qquad C = \sum_{k\ge1} PC_k.$$

Both sums are summable in $R[[t]]$: the $k$-th term lies in $t^kR[[t]]$.

## Depends on

- [Primitive sequences and primitive cycles](primitive-sequences-and-cycles.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)

## Proof depends on

- [Primitivity via distinct rotations](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word-iff-nodup-cyclic-permu.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, pp. 729–730](https://ac.cs.princeton.edu/home/AC.pdf): "which expresses that every sequence possesses a 'root' that is primitive", and "cycles can be composed from arbitrary repetitions of primitive cycles (each cycle has a primitive 'root')".
