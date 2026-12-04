# Mod-p-acyclic fibers of the Prüfer-to-circle classifying map

Let $p$ be prime and let $f:BC_{p^\infty}\to B\mathbb T$ be induced by $[a]\mapsto e^{2\pi ia}$ from the discrete Prüfer group into the continuous circle. Every homotopy fiber F of f is mod-p acyclic: the augmentation $\Sigma^\infty_+F\to\mathbb S$ is a mod-p equivalence.

## Proof sketch

Pull back the universal covering R→T along the discrete Prüfer inclusion; the preimage is the discrete group Z[1/p]. The contractibility of B(R) identifies the classifying fiber with B(Z[1/p]). This classifying space is modeled by the telescope of BZ≃S1 under degree-p maps: compact sphere maps and homotopies have bounded telescope height, so its fundamental group is the colimit Z[1/p] and its higher homotopy groups vanish. Applying the reduced suspension-spectrum functor gives the telescope of the degree-p maps on the suspended sphere. Multiplication by p is invertible on this telescope, so its mod-p cofiber vanishes. Transport over B(T) gives the same result for every fiber.

## Depends on

- [The discrete Prüfer p-group](../../../../../topological-groups/discrete-prufer-groups/discrete-prufer-p-group.md)
- [Topological group](../../../../../topological-groups/topological-group.md)

## Proof depends on

- [Finite cyclic subgroups exhaust the Prüfer group](../../../../../topological-groups/discrete-prufer-groups/prufer-finite-cyclic-filtration.md)

## Expansion

Compare the actual classifying-space models of the discrete Prüfer group and continuous circle with the Bockstein model and its fiber K(Z[1/p],1). Giving the circle the discrete topology does not construct this classifying-map comparison.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked source](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Proof of Lemma II.4.2, p262, and discussion after diagram (1), p266; direct classifying-fiber derivation using May1999Chapter16§5 pp128–129 and Hatcher2002Examples3F.1–3 pp311–312.
- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [checked source](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Examples3F.1–3, pp311–312, the localized integer and Prüfer colimits and their telescopes.
- J. Peter May, A Concise Course in Algebraic Topology, University of Chicago Press, 1999 — [checked source](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter16§5 pp128–129, well-pointed group classifying spaces and universal bundles; Chapter23§8 pp200–202, their classification and functoriality.
