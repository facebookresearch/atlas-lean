# Tuple- and equality-generating dependencies and the chase

A tuple-generating dependency is a sentence $\forall \bar{x}\,(\varphi(\bar{x}) \to \exists \bar{y}\,
\psi(\bar{x}, \bar{y}))$ and an equality-generating dependency is $\forall \bar{x}\,(\varphi(\bar{x}) \to
x_i = x_j)$, where $\varphi$ and $\psi$ are conjunctions of atoms.

A database assigns each natural-number relation name a finite set of rows of constants and labelled
nulls. Atoms match whole rows; the encoding imposes no fixed arity on a name. Every database state
in a step or sequence must also be globally finite. A trigger is a match of the body of a dependency
in the selected set of tuple-generating or equality-generating dependencies, respectively. A trigger
for a tuple-generating dependency is active if no extension of the match satisfies the head; a
restricted chase step applies one active trigger, adding the head atoms with a distinct labelled
null not occurring in the input for each distinct head-only variable. An equality-generating trigger
is active when the two terms it equates differ; an equality step for an active one replaces a null
by the other term, and fails if both terms are distinct constants. A chase sequence is successful
and terminating if it is finite, never fails, and ends in an instance satisfying all dependencies.

An infinite sequence takes one nonfailing step at each stage. The separate condition on such a
sequence is that every rule and assignment active at a stage is inactive at some later stage. With
tuple-generating dependencies alone, this means that the head is eventually satisfied. When equality
steps are allowed, losing the original body match also counts; the condition does not require the
head to become true on that original tuple.

## Sources

- R. Fagin, Ph. G. Kolaitis, R. J. Miller and L. Popa, *Data exchange: semantics and query answering*, Theoret. Comput. Sci. 336 (2005) 89–124, Definitions 3.1 and 3.2 (chase steps for tgds and egds, chase sequences). <https://www.cis.upenn.edu/~val/CIS650/DataX-tcs.pdf>
- Database Theory, Lecture 19: The Chase, TU Dresden, slide 2, which reproduces Definition 18.7 (dependencies). <https://iccl.inf.tu-dresden.de/w/images/5/54/Lecture-19-chase-4.pdf>
- A. Deutsch, A. Nash and J. Remmel, *The chase revisited*, PODS 2008, Appendix A, Definition 8(4); comparison for tuple-generating dependencies alone. <https://dbucsd.github.io/paperpdfs/2008_14.pdf>
