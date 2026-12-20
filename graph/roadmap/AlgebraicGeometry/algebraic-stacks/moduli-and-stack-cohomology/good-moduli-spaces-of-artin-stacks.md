# Good moduli spaces of Artin stacks

A good moduli space of an algebraic stack $\mathcal{X}$ is a quasi-compact cohomologically affine morphism $\phi \colon \mathcal{X} \to Y$ with $\mathcal{O}_Y \xrightarrow{\sim} \phi_* \mathcal{O}_{\mathcal{X}}$; under Alper's standing diagonal hypotheses, $\phi$ is surjective, universally closed, separates closed substacks, and is universal for maps to schemes.

Following Alper's standing conventions (§2), assume all schemes are quasi-separated and all algebraic stacks have quasi-compact and separated diagonals over a base scheme $S$. A quasi-compact morphism $\phi \colon \mathcal{X} \to Y$ from an algebraic stack $\mathcal{X}$ to an algebraic space $Y$ is **cohomologically affine** if $\phi_* \colon \mathrm{QCoh}(\mathcal{X}) \to \mathrm{QCoh}(Y)$ is exact, and is a **good moduli space** (Alper Definition 4.1) if it is cohomologically affine and the canonical map $\mathcal{O}_Y \to \phi_* \mathcal{O}_{\mathcal{X}}$ is an isomorphism.

**Theorem (Alper, Proposition 4.7, Theorem 4.16, and Theorem 6.6).** Let $\phi \colon \mathcal{X} \to Y$ be a good moduli space under the standing assumptions above. Then:

1. $\phi$ is surjective, universally closed, and universally submersive (in particular $Y$ carries the quotient topology from $|\mathcal{X}|$), and good moduli spaces are stable under arbitrary base change $Y' \to Y$ of algebraic spaces (Proposition 4.7(i));
2. for any two closed substacks $Z_1, Z_2 \subset \mathcal{X}$, $\mathrm{im}(Z_1 \cap Z_2) = \mathrm{im}(Z_1) \cap \mathrm{im}(Z_2)$ (Theorem 4.16(iii), Lemma 4.9(ii); in particular $\phi$ separates disjoint closed substacks);
3. for every algebraically closed $\mathcal{O}_S$-field $k$, $\phi$ induces a bijection $[\mathcal{X}(k)]/{\sim} \xrightarrow{\sim} Y(k)$ on closure-equivalence classes of geometric points, and the fibers of $\phi$ are geometrically connected (Theorem 4.16(iv), (vii)); and
4. $\phi \colon \mathcal{X} \to Y$ is universal for morphisms from $\mathcal{X}$ to schemes (Theorem 4.16(vi)), and when $\mathcal{X}$ is locally Noetherian, $\phi$ is universal for morphisms from $\mathcal{X}$ to algebraic spaces (Theorem 6.6).

## Depends on

- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Is Good](../quasi-coherent-sheaves-and-vector-bundles-on-stacks/cartesian-stack-modules/is-good.md)
- [Direct Image](../quasi-coherent-sheaves-and-vector-bundles-on-stacks/cartesian-stack-modules/direct-image.md)

## Proof depends on

- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Is Good](../quasi-coherent-sheaves-and-vector-bundles-on-stacks/cartesian-stack-modules/is-good.md)
- [Unit cartesian](../quasi-coherent-sheaves-and-vector-bundles-on-stacks/cartesian-stack-modules/unit-cartesian.md)

## Sources

- J. Alper, [*Good moduli spaces for Artin stacks*](https://doi.org/10.5802/aif.2833), Ann. Inst. Fourier 63 (2013), no. 6, §2 (p. 2354), Definition 4.1 (p. 2362), Proposition 4.7 (p. 2364), Lemma 4.9 (p. 2365), Theorem 4.16 (pp. 2367–2368), and Theorem 6.6 (p. 2376).
