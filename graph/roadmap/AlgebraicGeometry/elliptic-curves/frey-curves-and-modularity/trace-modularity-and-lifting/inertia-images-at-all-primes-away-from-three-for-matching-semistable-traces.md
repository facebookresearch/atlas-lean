# Inertia images at all primes away from three for matching semistable traces

Let $W$ be an integral Weierstrass equation with $\Delta(W)\ne0$ and no prime dividing both $\Delta(W)$ and $c_4(W)$. Assume $W[3]$, the points of $W(\overline{\mathbb Q})$ killed by $3$, is nonzero with no nonzero proper Galois-stable $\mathbb F_3$-subspace.

Let $G_{\mathbb Q}=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ and let $\rho\colon G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ be any continuous surjective homomorphism for the Krull and discrete topologies, respectively. Suppose its determinant is the mod-three cyclotomic character, the exponent of the action on cube roots of unity. For every prime $\ell\ne 3$ not dividing $\Delta(W)$, every valuation subring of $\overline{\mathbb Q}$ over $\ell$ and every $\sigma\in G_{\mathbb Q}$ preserving that subring and acting by $x\mapsto x^\ell$ on its residue field, suppose

$$
\operatorname{tr}(\rho(\sigma))=\ell+1-\#W(\mathbb F_\ell)\quad\text{in }\mathbb F_3,
$$

including the point at infinity in the count on the reduced curve.

For every prime $q\ne 3$ and every valuation subring $A$ of $\overline{\mathbb Q}$ over $q$, let $I_A$ consist of the elements of $G_{\mathbb Q}$ preserving $A$ and acting trivially on its residue field.

- At good reduction, $q\nmid\Delta(W)$, the group $\rho(I_A)$ is trivial.
- At multiplicative reduction, $q\mid\Delta(W)$, there is a basis of $\mathbb F_3^2$, allowed to depend on $A$, in which the entire group $\rho(I_A)$ is contained in

    $$
    \left\{\begin{pmatrix}1&b\\0&1\end{pmatrix}: b\in\mathbb F_3\right\}.
    $$

This includes split and nonsplit multiplicative reduction, also at $q=2$. In either reduction case,

$$
|\rho(I_A)|\mid 3\qquad\text{and}\qquad \gcd\bigl(|\rho(I_A)|,q\bigr)=1.
$$

## Depends on

- [Semistable integral equations](../frey-curves/is-semistable-model.md)
- [Reduction of a minimal Weierstrass equation](../../../../NumberTheory/arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/reduction-of-a-minimal-weierstrass-equation.md)
- [The mod-$p$ Galois representation](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [The cyclotomic character on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/ell-adic-cyclotomic-character-spec.md)
- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)

## Proof depends on

- [Conjugacy from good traces in dimension two over the field of three elements](conjugacy-from-good-traces-in-dimension-two-over-the-field-of-three-elements.md)
- [Minimal Weierstrass equations over a discrete valuation ring](../../../../NumberTheory/arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/minimal-weierstrass-equation-over-a-dvr.md)
- [Good reduction gives unramified torsion of invertible order](../../reduction-and-integral-models/good-reduction-torsion-unramified.md)
- [Rational membership in a valuation subring over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/rat-cast-mem-iff-padic-val-rat-nonneg.md)
- [Decomposition and inertia under completion](../../../../NumberTheory/algebraic-number-theory/cyclotomic-fields/subfields-of-cyclotomic-fields/decomposition-and-inertia-under-completion.md)
- [Residue Galois group as the quotient by inertia](../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/residue-galois-group-as-the-quotient-by-inertia.md)
- [Tate uniformization for multiplicative reduction](../../reduction-and-integral-models/tate-curve/tate-uniformization-for-multiplicative-reduction.md)
- [Inertia fixes roots of unity of residually invertible order](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/apply-eq-self-of-pow-eq-one-of-mem-inert.md)
- [Lagrange's theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md)

## Sources

The descriptions of the inertia images and the order bound are derived here. The inherited references give context for the coprimality conclusion and its hypotheses.

- Anthropic, *Fermat's Last Theorem in Lean 4*, [coprimality of the inertia image](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_natCard_inertia_map_coprime_of_isSemistableModel.lean#L22-L34), [local calculation and transfer](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_natCard_inertia_map_coprime_of_isSemistableModel.lean#L420-L500), [verification notes](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified) (not read; unverified).
- [Good primes and point counts](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Modularity.lean#L70-L86) and [inertia](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_Ramification.lean#L16-L22) (not read; unverified).
