# A nonzero inertia-fixed point forces an inertia image of order two

Let $W$ be a semistable integral Weierstrass model of nonzero discriminant. Assume $W[3]$, the points over $\overline{\mathbb Q}$ killed by $3$, is nonzero with no nonzero proper Galois-stable $\mathbb F_3$-subspace. Let $G_{\mathbb Q}$ be the absolute Galois group of $\mathbb Q$ and $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ a continuous surjective homomorphism with mod-three cyclotomic determinant.

Suppose that for each prime $\ell\ne3$ not dividing $\Delta(W)$, at every valuation subring of $\overline{\mathbb Q}$ over $\ell$, each $\sigma\in G_{\mathbb Q}$ preserving the subring and acting by $x\mapsto x^\ell$ on its residue field satisfies

$$\operatorname{tr}(\rho(\sigma))=\ell+1-\#W(\mathbb F_\ell)\quad\text{in }\mathbb F_3,$$

including the point at infinity in the count. Fix a valuation subring $A$ of $\overline{\mathbb Q}$ over $3$, with inertia group $I_A$. If there is a point $x\ne0$ of $W[3]$ such that $\sigma x=x$ for **every** $\sigma\in I_A$, then $|\rho(I_A)|=2$. The fixed point is for the action on the curve; the image size is for the given $\rho$.

## Depends on

- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)

## Proof depends on

- [Frobenius at a prescribed valuation](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)
- [A tame-character eigenvector in the supersingular case](../../torsion-and-galois-representations/supersingular-inertia/exists-inertia-mul-vec-eq-tame-character.md)

## Expansion

Separate conjugacy with the torsion representation from the calculation on torsion. In the ordinary or multiplicative case isolate injectivity of the determinant on the inertia image and the size of its range. In the supersingular case isolate the contradiction between a fixed vector and the tame character of order eight.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [inertia image at three](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_natCard_inertia_map_modThreeRep_eq_two_of_inertia_fixed_torsion.lean#L23-L36), [local cases and comparison](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_natCard_inertia_map_modThreeRep_eq_two_of_inertia_fixed_torsion.lean#L608-L682), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Action on torsion](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_GaloisRep.lean#L49-L77) and [inertia](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Ramification.lean#L16-L22).
