# Weighted repetition identities for lists and cycles

Let $H\in tR[[t]]$, with $R=\mathbb Q[u_1,\ldots,u_d]$, be the ordinary marked series of a class $X$ with no size-zero objects, so $t$ records size and $u_1,\ldots,u_d$ the parameters. Adjoin one further indeterminate $w$, not among them, to record the number of components, and work in $R[w][[t]]$: a family of lists or cycles over $X$ has weighted series $\sum t^{\text{size}}u^{\text{marks}}w^{\text{length}}$, which lies in $R[w][[t]]$ because an object of size $n$ has at most $n$ components. For $F\in R[w][[t]]$ write $F_r$ for the simultaneous scaling $t\mapsto t^r$, $u_i\mapsto u_i^r$, $w\mapsto w^r$.

Let $S$ be the weighted series of the nonempty lists over $X$ and $PS$ that of those that are [primitive](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md), that is, not a repetition $\tau^j$ of a shorter list with $j\ge2$. Let $C$ be the weighted series of the cycles over $X$, the nonempty lists modulo rotations, and $PC$ that of the cycles all of whose linear representations are primitive. Grouping each object with a primitive root gives

$$S = \sum_{r\ge1} PS_r, \qquad C = \sum_{r\ge1} PC_r.$$

Each sum is summable in $R[w][[t]]$, the $r$-th term lying in $t^rR[w][[t]]$.

## Depends on

- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Cycle construction for unlabelled classes](../ordinary-symbolic-method/cycle-construction.md)
- [Primitive words](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Proof depends on

- [Uniqueness of the primitive root of a word](../../../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/unique-primitive-root.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, pp. 729–730](https://ac.cs.princeton.edu/home/AC.pdf), which states the two identities with one mark: "which expresses that every sequence possesses a 'root' that is primitive", and "cycles can be composed from arbitrary repetitions of primitive cycles (each cycle has a primitive 'root')". The same grouping gives the identities above, the scaling now acting on the parameter marks and on $w$ as well; the book obtains the multivariate form of the cycle rule from this argument "by a simple adaptation" ([Appendix A.4, p. 730](https://ac.cs.princeton.edu/home/AC.pdf)).
