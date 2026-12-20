# Projective-geometry recovery of additive field structure from Kummer and valuation data

For a function field $F/k$ with $\operatorname{tr.deg}_k F \ge 2$ over $k = \overline{\mathbb{F}}_p$ ($\ell \neq p$), the set of projective lines $\mathbb{P}(ka + kb) \subseteq \mathbb{P}_k(F)$ is determined by $\mathcal{G}_F^c$ and its recovered valuation data, determining the additive structure of $F$.

Let $k = \overline{\mathbb{F}}_p$ be an algebraic closure of a finite field, let $\ell \neq p$ be a prime, and let $F/k$ be a finitely generated function field with $\operatorname{tr.deg}_k F \ge 2$. Because $k^\times$ is torsion and $\ell$-divisible, Kummer duality identifies the $\ell$-adic completion of $F^\times / k^\times$ with $\operatorname{Hom}(\mathcal{G}_F^a, \mathbb{Z}_\ell(1))$, and the recovered inertia groups $I_v$ of quasi-divisorial valuations identify the rational subgroup $\mathbb{P}_k(F) = F^\times / k^\times$.

**Theorem (Bogomolov–Tschinkel; Pop).** From the maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$ and the inertia-decomposition pairs $(I_v, D_v)$ of the quasi-divisorial valuations of $F/k$ recovered from it, one canonically recovers the collection of projective lines $\mathbb{P}(ka + kb) \subseteq \mathbb{P}_k(F) = F^\times / k^\times$ (for $k$-linearly independent $a, b \in F^\times$). Since $\dim_k F \ge 3$, the Fundamental Theorem of Projective Geometry recovers the $k$-vector-space addition on $F$ (and hence the field $F^{\mathrm{perf}}$ up to Frobenius and $\mathbb{Z}_\ell^\times$-scaling) from the projective space $\mathbb{P}_k(F)$ and its family of projective lines.

## Depends on

- [Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$](pro-l-abelian-by-central-galois-quotient.md)
- [Recovery of valuations and inertia groups from commuting-liftable subgroups](valuation-recovery-from-commuting-liftable-subgroups.md)
- [Injectivity of the Bogomolov–Pop reconstruction correspondence](../../../FieldTheory/galois-theory/infinite-galois-theory-and-absolute-galois-groups/bogomolov-pop-graph-injectivity.md)

## Proof depends on

- [Recovery of valuations and inertia groups from commuting-liftable subgroups](valuation-recovery-from-commuting-liftable-subgroups.md)
- [Injectivity of the Bogomolov–Pop reconstruction correspondence](../../../FieldTheory/galois-theory/infinite-galois-theory-and-absolute-galois-groups/bogomolov-pop-graph-injectivity.md)
- [Restriction of Kummer characters to divisorial inertia](kummer-restriction-to-divisorial-inertia.md)

## Expansion

Expand into: (1) recovery of the rational Kummer lattice $F^\times / k^\times$ inside $\operatorname{Hom}(\mathcal{G}_F^a, \mathbb{Z}_\ell(1))$ from the $\ell$-adic valuation pairing on quasi-divisorial inertia groups; (2) Bogomolov–Tschinkel's and Pop's group-theoretic detection of algebraically dependent pairs and 1-dimensional function subfields $E/k$ inside $F/k$ via rational quotients of $\mathcal{G}_F^c$; (3) characterization of projective lines $\mathbb{P}(ka + kb)$ inside $\mathbb{P}_k(F)$ using valuation-theoretic line criteria on 1-dimensional subfields (Bogomolov–Tschinkel, Sections 6–8; Pop, Section 5); and (4) application of the Fundamental Theorem of Projective Geometry to reconstruct the additive structure of $F^{\mathrm{perf}}$.

The [Kummer restriction formula](kummer-restriction-to-divisorial-inertia.md) supplies the local divisorial-inertia input for step (1), but steps (1)–(4) remain to be developed.

## Sources

- Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*, Geometric and Functional Analysis 18 (2008), no. 2, 400–462 ([doi:10.1007/s00039-008-0665-8](https://doi.org/10.1007/s00039-008-0665-8)), Sections 6–8, Theorem 7.1 and Theorem 8.3, pp. 428–445.
- Florian Pop, *On the birational anabelian program initiated by Bogomolov I*, Inventiones Mathematicae 187 (2012), no. 3, 511–533 ([doi:10.1007/s00222-011-0331-x](https://doi.org/10.1007/s00222-011-0331-x)), Section 5, Proposition 5.2 and Theorem 5.4, pp. 527–532.
