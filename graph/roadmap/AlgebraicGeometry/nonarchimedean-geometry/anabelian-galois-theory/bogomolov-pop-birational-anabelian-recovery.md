# Bogomolov–Pop pro-$\ell$ birational anabelian recovery theorem

For function fields $K/\overline{\mathbb{F}}_p$ and $L/\overline{\mathbb{F}}_q$ of transcendence degree $\ge 2$ ($\ell \neq p, q$), every isomorphism $\mathcal{G}_L^c \xrightarrow{\sim} \mathcal{G}_K^c$ is induced by a unique isomorphism $K^{\mathrm{perf}} \xrightarrow{\sim} L^{\mathrm{perf}}$ up to Frobenius and $\mathbb{Z}_\ell^\times$-scaling.

Let $\ell$ be a prime and let $K/k$ and $L/l$ be finitely generated function fields of transcendence degree at least $2$ over algebraic closures of finite fields $k = \overline{\mathbb{F}}_p$ and $l = \overline{\mathbb{F}}_q$ with $\ell \neq p$ and $\ell \neq q$.

**Theorem (Bogomolov–Tschinkel; Pop).** Let $\Phi : \mathcal{G}_L^c \xrightarrow{\sim} \mathcal{G}_K^c$ be a continuous group isomorphism of maximal pro-$\ell$ abelian-by-central Galois quotients (equivalently, a continuous isomorphism $\Phi^a : \mathcal{G}_L^a \xrightarrow{\sim} \mathcal{G}_K^a$ preserving commuting-liftable pairs). Then $p = q$ and there exists a field isomorphism $\alpha : K^{\mathrm{perf}} \xrightarrow{\sim} L^{\mathrm{perf}}$ mapping $k$ onto $l$ together with an $\ell$-adic unit $\varepsilon \in \mathbb{Z}_\ell^\times$ such that the induced map on $\mathcal{G}^a$ equals $\varepsilon \cdot \Phi^a$. Combined with the injectivity of the reconstruction correspondence, $\alpha$ is unique up to postcomposition by Frobenius automorphisms.

## Depends on

- [Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](pro-l-abelian-by-central-galois-quotient.md)
- [Recovery of valuations and inertia groups from commuting-liftable subgroups](valuation-recovery-from-commuting-liftable-subgroups.md)
- [Projective-geometry recovery of additive field structure from Kummer and valuation data](fundamental-theorem-of-projective-geometry-recovery-of-additive-structure.md)
- [Injectivity of the Bogomolov–Pop reconstruction correspondence](../../../FieldTheory/galois-theory/infinite-galois-theory-and-absolute-galois-groups/bogomolov-pop-graph-injectivity.md)

## Proof depends on

- [Commuting-liftable pairs in $\mathcal{G}_F^a$ and Milnor $K_2$ cup-product duality](commuting-liftable-pairs-and-cup-product-vanishing.md)
- [Recovery of valuations and inertia groups from commuting-liftable subgroups](valuation-recovery-from-commuting-liftable-subgroups.md)
- [Projective-geometry recovery of additive field structure from Kummer and valuation data](fundamental-theorem-of-projective-geometry-recovery-of-additive-structure.md)
- [Bloch–Kato norm-residue isomorphism theorem (Voevodsky–Rost theorem)](../valuations-and-milnor-k-theory/bloch-kato-norm-residue-isomorphism-theorem.md)

## Expansion

Expand into the complete Bogomolov–Tschinkel / Pop reconstruction pipeline: (1) group-theoretic detection of inertia/decomposition pairs $(I_v, D_v)$ for quasi-divisorial valuations from $\mathcal{G}_K^c$ using Merkurjev–Suslin / Bloch–Kato; (2) recovery of the rational Kummer lattice $K^\times / k^\times$ inside $\operatorname{Hom}(\mathcal{G}_K^a, \mathbb{Z}_\ell(1))$ using the $\ell$-adic valuation pairing and divisorial flags; (3) verification of the collinearity axioms for 1-dimensional rational sublines $\mathbb{P}(k + kx)$ from commuting-liftable valuation subgroups; and (4) application of the Fundamental Theorem of Projective Geometry to build the field isomorphism $K^{\mathrm{perf}} \xrightarrow{\sim} L^{\mathrm{perf}}$, matching the already-stated injectivity correspondence.

## Sources

- Fedor A. Bogomolov, *On two conjectures in birational algebraic geometry*, in *Algebraic Geometry and Analytic Geometry* (Tokyo, 1990), ICM-90 Satellite Conference Proceedings, Springer, 1991, pp. 26–52 ([doi:10.1007/978-4-431-68172-4_2](https://doi.org/10.1007/978-4-431-68172-4_2)), Conjecture 2 and Sections 2–4, pp. 27–45.
- Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*, Geometric and Functional Analysis 18 (2008), no. 2, 400–462 ([doi:10.1007/s00039-008-0665-8](https://doi.org/10.1007/s00039-008-0665-8)), Theorem 1, pp. 401–404.
- Florian Pop, *On the birational anabelian program initiated by Bogomolov I*, Inventiones Mathematicae 187 (2012), no. 3, 511–533 ([doi:10.1007/s00222-011-0331-x](https://doi.org/10.1007/s00222-011-0331-x)), Main Theorem (Theorem 1.2), pp. 512–515 and 530–532.
