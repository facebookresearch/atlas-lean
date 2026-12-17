# Extension of a disc automorphism to the closed disc

Let $D=\{z\in\mathbb C:|z|<1\}$ and $K=\{z\in\mathbb C:|z|\le1\}$. Suppose $f:D\to D$ is bijective and has a complex derivative at every point of $D$. There is a homeomorphism $F:K\to K$ such that $F(z)=f(z)$ for every $z\in D$.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md)
- [Closed Disc](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md): take centre zero and radius one.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the scalar field is $\mathbb C$.
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the closed disc has the topology inherited from the plane.

## Proof depends on

- [Automorphisms of the open unit disc](../unit-disc-automorphisms.md)

## Expansion

Attach the continuity and inverse of the fractional map on the closed disc, including its preservation of the boundary circle, from Lemma 4.6.1 (pp. 21–22), as used with Theorem 4.6.4 in Remark 4.6.5 (p. 23).

- Prove that a one-to-one map of $D$ onto $D$ with a complex derivative at every point of $D$ has the form $\lambda\varphi_a$ with $|\lambda|=1$, $a\in D$ and $\varphi_a(z)=(z-a)/(1-\bar az)$ (Ash and Novinger, 2004, §4.6, Theorem 4.6.4 and its proof, p. 23).
- Prove that for $a\in D$ the map $\varphi_a$ is continuous on $K$ and has inverse $\varphi_{-a}$ (Ash and Novinger, 2004, §4.6, Lemma 4.6.1 and its proof, pp. 21–22; the inverse follows by composition, as indicated there).
- Prove that for $a\in D$ the map $\varphi_a$ maps the circle $|z|=1$ into itself and $D$ into $D$ (Ash and Novinger, 2004, §4.6, Lemma 4.6.1 and its proof, pp. 21–22).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 4, §4.6, Remark 4.6.5, p. 23, following Theorem 4.6.4 on the same page. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003075635id_/https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf).
- Ash and Novinger, same edition, chapter 1, §1.3, Definition 1.3.1, p. 4 (complex differentiability). [Original chapter](https://faculty.math.illinois.edu/~r-ash/CV/CV1.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003092452id_/https://faculty.math.illinois.edu/~r-ash/CV/CV1.pdf).

## Related topics

- [A bijective holomorphic map of one-dimensional complex manifolds is biholomorphic](exists-homeomorph-of-bijective.md): the homeomorphism of the open disc itself, without its boundary.
