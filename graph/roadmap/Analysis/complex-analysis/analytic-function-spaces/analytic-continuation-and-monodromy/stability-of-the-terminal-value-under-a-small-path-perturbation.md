# Stability of the terminal value under a small path perturbation

Let $\gamma:[0,1]\to\mathbb C$ be a continuous path from $p$ to $q$. Let $f$ be holomorphic on a connected open neighborhood of $p$ and suppose it admits analytic continuation along $\gamma$, with terminal value $v$ at $q$. Then there exists $\varepsilon>0$ such that every continuous path $\sigma:[0,1]\to\mathbb C$ with the same two endpoints and

$$|\sigma(t)-\gamma(t)|<\varepsilon\qquad\text{for every }t\in[0,1]$$

also admits continuation of $f$, and its terminal value at $q$ is $v$. No continuation hypothesis is imposed on paths other than $\gamma$.

Continuation is understood through a finite chain of holomorphic function elements along the path: the first agrees with $f$ on a disc about $p$, and the last gives the value at $q$.

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the paths have the same parameter interval and endpoints and are compared at the same parameter values.
- [Holomorphic function element](holomorphic-function-element.md): each element is a holomorphic function on its disc; the initial one is a restriction of $f$.

## Proof depends on

- [Analytic continuation along a curve](analytic-continuation-along-a-curve.md): by definition, a continuation along $\gamma$ supplies a partition and a chain of elements agreeing on consecutive overlaps, with each closed path piece in its assigned disc. Conversely, if the same discs contain the corresponding pieces of $\sigma$, the same chain defines a continuation along $\sigma$.
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): the portion of the path traced on each closed subinterval is a compact subset of its open disc.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): for a disc of center $c$ and radius $r$, the continuous margin $r-|z-c|$ attains a positive minimum on its compact path piece. Choose $\varepsilon$ smaller than all these finitely many minima. By the triangle inequality the pieces of $\sigma$ remain in the same discs. The last function is unchanged and is evaluated at the same point $q$, so its value is $v$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=225), v1.10 (November 5, 2026), §10.2, Proposition 10.2.4 and proof, printed p. 225. [Definition 10.2.1 and Proposition 10.2.3, p. 224](https://www.jirka.org/ca/ca.pdf#page=224), give continuation and the finite-disc criterion. The criterion is stated; its proof is posed as Exercise 10.2.3.
