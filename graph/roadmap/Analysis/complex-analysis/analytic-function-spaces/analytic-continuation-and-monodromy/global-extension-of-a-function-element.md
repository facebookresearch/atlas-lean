# Global extension of a continuable function element

Suppose $U\subseteq\mathbb C$ is a simply connected plane region and $(f,D)$ is a function element in $U$. If $(f,D)$ admits continuation along every curve in $U$ that starts anywhere in $D$, there exists a function $G:U\to\mathbb C$ that has a complex derivative at every point of $U$ and agrees with $f$ on $D$.

## Depends on

- [Is Plane Domain](../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Holomorphic function element](holomorphic-function-element.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Analytic continuation along a curve](analytic-continuation-along-a-curve.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the scalar field to be $\mathbb C$.

## Proof depends on

- [Analytic continuation by a chain of discs](continuation-by-a-chain-of-discs.md)
- [Generalized analytic function on a plane region](generalized-analytic-function.md)
- [Monodromy theorem for generalized analytic functions](monodromy-for-generalized-analytic-functions.md)

## Expansion

Attach the verification that the continuation class of the initial element covers the region and that each member continues along all admissible curves, as in the proof outline for Theorem 4.9.13 (p. 44).

- Prove that if $U$ is a simply connected plane region and $(f,D)$ is a function element in $U$ that admits continuation along every curve in $U$ starting in $D$, then the collection $\Phi$ of all continuations of $(f,D)$ in $U$ is a generalized analytic function on $U$, and each of its elements admits continuation along every curve in $U$ starting at a point of its disc (stated without proof in Ash and Novinger, 2004, §4.9, proof outline of Theorem 4.9.13, p. 44).
- Prove that if $U$ is a plane region in which each loop can be deformed within $U$ to the constant loop at its base point while keeping that point fixed, $\Phi$ is a generalized analytic function on $U$, and for every $(f,D)\in\Phi$ and every curve in $U$ starting at a point of $D$ the element $(f,D)$ admits continuation along that curve, then there exists a function $G:U\to\mathbb C$ that has a complex derivative at every point of $U$ and satisfies $G|_D=f$ for every $(f,D)\in\Phi$ ([Monodromy theorem for generalized analytic functions](monodromy-for-generalized-analytic-functions.md)).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 4, §4.9, Theorem 4.9.13, p. 44; simple connectedness in Definition 4.9.12 on the same page. [Original chapter on Robert Ash’s faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003075635id_/https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf).
