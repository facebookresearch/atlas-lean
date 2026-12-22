# Tame inertia away from three for a representation matching the curve

Let $W/\mathbb Z$ be a semistable Weierstrass model with $\Delta(W)\ne0$ and irreducible $W[3]$: the points over $\overline{\mathbb Q}$ killed by $3$ form a nonzero space with no nonzero proper Galois-stable $\mathbb F_3$-subspace. Let $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ be **any** continuous surjective homomorphism from the absolute Galois group of $\mathbb Q$ with mod-three cyclotomic determinant and the following trace property.

At each prime $\ell\ne3$ with $\ell\nmid\Delta(W)$, for every valuation subring of $\overline{\mathbb Q}$ over $\ell$ and every automorphism $\sigma$ preserving it and acting by the $\ell$-th power on its residue field, $\operatorname{tr}(\rho(\sigma))$ equals $\ell+1-\#W(\mathbb F_\ell)$ modulo three, counting the point at infinity.

Then for every prime $q\ne3$ and every valuation subring $A$ of $\overline{\mathbb Q}$ over $q$, with inertia group $I_A\subseteq G_{\mathbb Q}$,

$$\gcd\bigl(|\rho(I_A)|,q\bigr)=1.$$

The conclusion includes primes dividing the discriminant.

## Depends on

- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)

## Proof depends on

- [Frobenius at a prescribed valuation](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)

## Expansion

Separate the conjugacy argument for the given representation and the torsion representation from the local argument on the latter. At $q\ne3$, isolate unipotence from semistability, then the exponent-three calculation and the exclusion of an element of order $q$.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [coprimality of the inertia image](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_natCard_inertia_map_coprime_of_isSemistableModel.lean#L22-L34), [local calculation and transfer](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_natCard_inertia_map_coprime_of_isSemistableModel.lean#L420-L500), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Good primes and point counts](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean#L70-L86) and [inertia](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Ramification.lean#L16-L22).
