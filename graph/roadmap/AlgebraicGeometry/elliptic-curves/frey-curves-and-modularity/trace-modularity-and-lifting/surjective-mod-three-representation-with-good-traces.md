# A surjective mod-three representation matching the good traces

Let $W$ be an integral Weierstrass equation with $\Delta(W)\ne0$ and no prime dividing both $\Delta(W)$ and $c_4(W)$. Suppose the points of $W(\overline{\mathbb Q})$ killed by $3$ form a nonzero $\mathbb F_3$-space whose only subspaces stable under $G_{\mathbb Q}=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ are zero and the whole space.

There is a continuous surjective homomorphism

$$\rho:G_{\mathbb Q}\longrightarrow\mathrm{GL}_2(\mathbb F_3)$$

for the Krull topology on the source and the discrete topology on the target. Its determinant is the mod-three cyclotomic character (the exponent of the action on cube roots of unity). For every prime $\ell\ne3$ not dividing $\Delta(W)$, every valuation subring $A$ of $\overline{\mathbb Q}$ over $\ell$, and every $\sigma\in G_{\mathbb Q}$ preserving $A$ and acting by $x\mapsto x^\ell$ on its residue field,

$$\operatorname{tr}(\rho(\sigma))=a_\ell(W)\bmod 3,\qquad a_\ell(W)=\ell+1-\#W(\mathbb F_\ell),$$

where the count includes the point at infinity on the reduced equation.

## Depends on

- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)

## Expansion

Separate the choice of a basis and continuity of the torsion action from its determinant, trace and image. For surjectivity, split off the case of nontrivial inertia away from three, where the image supplies a nonidentity unipotent matrix. Treat the obstruction to irreducibility in the unramified-away-from-three case separately.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [trace and determinant statement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FLT_LedgerRows_ledg5_no2_hcurve_continuous.lean#L19-L30), [surjectivity and assembly](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FLT_LedgerRows_ledg5_no2_hcurve_continuous.lean#L274-L331), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Cyclotomic character](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_GaloisRep_ModThreeCyclotomic.lean#L10-L22), [arithmetic Frobenius](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_FrobeniusTrace.lean#L51-L53) and [irreducibility](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_GaloisRep.lean#L66-L77).
