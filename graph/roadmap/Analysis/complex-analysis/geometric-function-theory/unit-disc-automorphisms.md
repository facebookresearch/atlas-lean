# Automorphisms of the open unit disc

Let $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ be the open unit disc. A map $f\colon \mathbb{D} \to \mathbb{D}$ is an automorphism of $\mathbb{D}$, that is, a bijective holomorphic map of $\mathbb{D}$ onto itself, if and only if there are a real number $\theta$ and a complex number $\alpha$ with $|\alpha| < 1$ such that $f(z) = e^{i\theta}\,\frac{\alpha - z}{1 - \bar\alpha z}$ for all $z \in \mathbb{D}$.

## Depends on

- [Open unit disc](riemann-mapping-theorem/unit-disk.md)
- [Holomorphic function](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../cauchy-theory/maximum-modulus-principle.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [A bijective holomorphic map of one-dimensional complex manifolds is biholomorphic](injective-holomorphic-maps/exists-homeomorph-of-bijective.md): the inverse of a bijective holomorphic map of $\mathbb D$ is holomorphic.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md)
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](schwarz-pick-lemma/schwarz-lemma.md)
- [Values, derivatives and inverse of the disc map sending a point to zero](schwarz-pick-lemma/values-derivatives-and-inverse-of-the-disc-map-sending-a-to-zero.md): $(\alpha - z)/(1 - \bar\alpha z) = -\phi_\alpha(z)$, and $\phi_\alpha$ is an automorphism of $\mathbb D$ with inverse $\phi_{-\alpha}$.

## Sources

- Lars V. Ahlfors, Complex Analysis, 3rd ed., McGraw-Hill, 1979, Chapter 4, Section 3.4 (Theorem 13, Schwarz's lemma, and Exercise 5).
- Elias M. Stein and Rami Shakarchi, Complex Analysis, Princeton Lectures in Analysis II, Princeton University Press, 2003.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (CC BY-SA 4.0), Definition 2.2.7 (automorphisms as biholomorphisms of a set onto itself), Lemma 3.5.1 (Schwarz's lemma), Propositions 3.5.2 and 3.5.3 (Section 3.5.2, pp. 88–89), and Theorem 5.6.3 (p. 147), by which the inverse of an injective holomorphic map is holomorphic, so that bijective holomorphic self-maps of $\mathbb D$ are biholomorphisms. Lebl writes the automorphisms as $e^{i\theta}(z-a)/(1-\bar az)$, the same family as above with $\theta$ replaced by $\theta+\pi$.
