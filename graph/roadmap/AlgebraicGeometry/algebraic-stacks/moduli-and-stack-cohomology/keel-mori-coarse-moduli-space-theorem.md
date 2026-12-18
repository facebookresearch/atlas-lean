# Keel–Mori theorem on coarse moduli spaces

Every algebraic stack $\mathcal{X}$ whose inertia stack $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$ is finite (in particular every separated Deligne–Mumford stack) admits a uniform categorical moduli space $f \colon \mathcal{X} \to M$ which is separated, quasi-compact, and a universal homeomorphism, and is a coarse moduli space over a locally Noetherian base.

Let $\mathcal{X}$ be an algebraic stack over a base scheme $S$.

**Theorem (Keel–Mori, Conrad, Rydh).** Assume that the inertia morphism $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$ is finite. Then there exists an algebraic space $M$ over $S$ and a morphism

$$f \colon \mathcal{X} \longrightarrow M$$

such that:

1. (**General uniform categorical moduli space, `Tag 0DUT`**) With no Noetherian or finite-presentation assumptions, $f \colon \mathcal{X} \to M$ is a **uniform categorical moduli space** (for every flat morphism of algebraic spaces $M' \to M$, $M' \times_M \mathcal{X} \to M'$ is a categorical moduli space), and $f$ is **separated**, **quasi-compact**, and a **universal homeomorphism**.
2. (**Coarse moduli space over locally Noetherian bases**) When $\mathcal{X}$ is locally of finite presentation over a locally Noetherian base $S$ (Keel–Mori Theorem 1.1; Olsson Theorem 11.1.2), for every algebraically closed field $\Omega$ the induced map $|\mathcal{X}(\Omega)|/{\cong} \to M(\Omega)$ is bijective, so $f \colon \mathcal{X} \to M$ is a **coarse moduli space** (and likewise in the general quasi-separated case by Rydh Theorem 6.12).
3. (**Separated Deligne–Mumford stacks**) If $\mathcal{X}$ is a separated Deligne–Mumford stack (more generally any separated algebraic stack whose diagonal is finite), then $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$ is finite as a base change of $\Delta_{\mathcal{X}}$, so the theorem applies directly.

## Expansion

Decompose into: (1) étale-local structure theorem for algebraic stacks with finite inertia (`Tag 0DUE`), covering $\mathcal{X}$ by stabilizer-preserving étale morphisms from well-nigh affine quotient stacks $[U/G]$; (2) construction of uniform categorical moduli spaces for well-nigh affine stacks via finite-group invariant subrings (`Tag 0DUP`, `Tag 0DUR`); (3) descent of étale stabilizer-preserving morphisms between well-nigh affine stacks to étale morphisms of affine moduli spaces (`Tag 0DUQ`); (4) gluing the local affine moduli spaces along an étale equivalence relation to produce the global algebraic space $M$ (`Tag 0DUT`); and (5) verification of geometric-point bijectivity under the Keel–Mori / Rydh hypotheses.

## Depends on

- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Inertia stack and relative inertia of an algebraic stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Quotient of an étale equivalence relation is an algebraic space](../algebraic-spaces/quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md)
- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Finite locally free groupoid presentation of well-nigh affine stacks](finite-locally-free-groupoid-presentation-of-well-nigh-affine-stacks.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Uniform categorical moduli spaces of well-nigh affine stacks](uniform-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Étale descent between well-nigh affine stacks](etale-descent-between-well-nigh-affine-stacks.md)
- [Separated étale descent over well-nigh affine stacks](separated-etale-descent-over-well-nigh-affine-stacks.md)
- [Étale-local well-nigh affine covering for finite inertia](etale-local-well-nigh-affine-covering-for-finite-inertia.md)
- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Inertia stack and relative inertia of an algebraic stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md)
- [Quotient of an étale equivalence relation is an algebraic space](../algebraic-spaces/quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md)
- [Zariski's main theorem for algebraic spaces](../algebraic-spaces/zariskis-main-theorem-for-algebraic-spaces.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Theorem ([Tag 0DUT](https://stacks.math.columbia.edu/tag/0DUT)), Lemma ([Tag 0DUE](https://stacks.math.columbia.edu/tag/0DUE)), Lemma ([Tag 0DUP](https://stacks.math.columbia.edu/tag/0DUP)), Lemma ([Tag 0DUQ](https://stacks.math.columbia.edu/tag/0DUQ)), and Lemma ([Tag 0DUR](https://stacks.math.columbia.edu/tag/0DUR)).
- S. Keel and S. Mori, [*Quotients by groupoids*](https://doi.org/10.2307/2951828), Ann. of Math. (2) 145 (1997), no. 1, Theorem 1.1, pp. 193–213.
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, Theorem 11.1.2.
- D. Rydh, [*Existence and properties of geometric quotients*](https://doi.org/10.1090/S1056-3911-2012-00592-X), J. Algebraic Geom. 22 (2013), no. 4, Theorem 6.12, pp. 629–669.
