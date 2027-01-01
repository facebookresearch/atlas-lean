# Conjugacy from good traces in dimension two over the field of three elements

Give $G_{\mathbb Q}=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ the Krull topology and $\mathrm{GL}_2(\mathbb F_3)$ the discrete topology. Let

$$
\rho_1,\rho_2\colon G_{\mathbb Q}\longrightarrow\mathrm{GL}_2(\mathbb F_3)
$$

be continuous homomorphisms, at least one of them surjective. Suppose their traces agree at arithmetic Frobenius for all but finitely many primes at which both are unramified.

Here a valuation subring $A$ of $\overline{\mathbb Q}$ over a prime $\ell$ has $\ell$ as a nonunit. Its inertia group $I_A$ consists of the automorphisms preserving $A$ and acting trivially on its residue field. Unramified at $\ell$ means trivial on every such $I_A$. An arithmetic Frobenius lift at $A$ preserves $A$ and acts by $x\mapsto x^\ell$ on the residue field. The trace equality is for every such $A$ and lift at each of the indicated primes.

Then a single $P\in\mathrm{GL}_2(\mathbb F_3)$ satisfies

$$
\rho_2(g)=P\rho_1(g)P^{-1}\qquad(g\in G_{\mathbb Q}).
$$

In particular, let $W$ be a semistable integral Weierstrass model with $\Delta(W)\ne 0$. Suppose $W[3]$, the points of $W(\overline{\mathbb Q})$ killed by $3$, is nonzero and has no nonzero proper Galois-stable $\mathbb F_3$-subspace. Let $\rho\colon G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ be any continuous surjective homomorphism whose determinant is the mod-three cyclotomic character, the exponent of the action on cube roots of unity. For every prime $\ell\ne3$ with $\ell\nmid\Delta(W)$, every valuation subring over $\ell$ and every arithmetic Frobenius lift $\sigma$ there, assume

$$
\operatorname{tr}(\rho(\sigma))=\ell+1-\#W(\mathbb F_\ell)\quad\text{in }\mathbb F_3,
$$

counting the point at infinity on the reduced curve. Then there is an $\mathbb F_3$-basis of $W[3]$ in which its Galois action is $\rho$.

## Depends on

- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [The mod-$p$ Galois representation](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [The cyclotomic character on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/ell-adic-cyclotomic-character-spec.md)
- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)

## Proof depends on

- [Chebotarev density theorem](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md)
- [A valuation and Frobenius lift over each rational prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-rat.md)
- [Frobenius at a prescribed valuation](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)
- [The residue field of a valuation subring of an algebraically closed field](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/is-alg-closed-residue-field.md)
- [Residue fields in algebraic extensions of the rationals](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/algebra-is-algebraic-zmod-residue-field.md)
- [The structure of prime-power torsion](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)
- [Open stabilizers of points under the Galois action](../../torsion-and-galois-representations/is-open-stabilizer.md)
- [Good reduction gives unramified torsion of invertible order](../../reduction-and-integral-models/good-reduction-torsion-unramified.md)
- [Reduction is bijective on torsion of invertible order](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/reduce-torsion-bijective.md)
- [Reduction of a Frobenius lift to arithmetic Frobenius](../../reduction-and-integral-models/reduction-of-elliptic-curves/reduce-point-map-of-is-frobenius-at.md)
- [The quadratic relation for Frobenius](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/frobenius-quadratic-relation.md)
- [Cayley–Hamilton for two-by-two matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)
- [Frobenius factorization and degrees](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [The dual isogeny](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md)
- [Composition and addition of dual isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md)
- [Separability of multiplication by an integer](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/separability-of-multiplication-by-m.md)
- [Factorization through a separable isogeny with contained kernel](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/factorization-through-a-separable-isogeny.md)

## Sources

The trace criterion and its application are derived here. The inherited references concern the setting of the curve application, not the general criterion.

- Anthropic, *Fermat's Last Theorem in Lean 4*, [the inertia statement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_natCard_inertia_map_coprime_of_isSemistableModel.lean#L22-L34) and [the transfer to a matching representation](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_natCard_inertia_map_coprime_of_isSemistableModel.lean#L420-L500) (not read; unverified).
- [Good primes and point counts](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean#L70-L86) and [inertia](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Ramification.lean#L16-L22) (not read; unverified).
