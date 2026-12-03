# Motivic fibrancy of Eilenberg–MacLane sheaves

Let $k$ be a perfect field and let $\mathcal C$ be the category of Nisnevich sheaves of abelian groups on the smooth separated finite-type site. For an abelian group $V$, $p,q\in\mathbb Z$, and the canonical coefficient complex $V(q)=\mathbb Z(q)\otimes V$ (zero for $q<0$), choose a termwise-injective K-injective representative $J$ with a quasi-isomorphism $V(q)\to J$. Then

$$
K(p,q,V)=U\Gamma\tau_{\leq0}(J[p])
$$

is fibrant in the pointed local injective Nisnevich model and is $\mathbb A^1$-local. Good truncation uses the kernel of the outgoing differential in degree zero; $U$ gives the zero base point.

The same conclusion applies to a specified coefficient realization $C_q(V)$ with a source-compatible derived identification $C_q(V)\simeq V(q)$ and a termwise-injective K-injective representative. For each smooth scheme $T$ and $n\geq0$,

$$
\pi_n K(p,q,V)(T)\cong H^{p-n}_{\mathrm{Nis}}(T,V(q)).
$$

## Proof sketch

Degreewise reduced-free abelian presheaves preserve monomorphisms, and Nisnevich sheafification is exact. Evaluating normalized chains at Nisnevich points shows that local weak equivalences become quasi-isomorphisms. Thus the left adjoint sends local acyclic monomorphisms to acyclic monomorphisms of complexes. Its Dold–Kan/good-truncation right adjoint sends an injective-fibrant resolved complex to a Nisnevich-fibrant simplicial presheaf. The canonical coefficient cohomology sheaves are strictly Nisnevich $\mathbb A^1$-invariant over a perfect field. The bounded-above canonical coefficient complex and the finite Nisnevich cohomological dimension of each smooth scheme give the convergent hyperext comparison, hence hypercohomology invariance in every degree. A chosen unbounded K-injective representative computes this same derived object; it need not itself be bounded above. The displayed homotopy-group formula then makes projection $T\times\mathbb A^1\to T$ a weak equivalence on the Kan section objects.

## Depends on

- [Eilenberg–MacLane realizations](../../../not-yet-classified/motivic-eilenberg-mac-lane-models/k.md)

## Proof depends on

- [Termwise-injective resolutions of Nisnevich coefficient complexes](termwise-injective-motivic-resolution.md)
- [Reduced free sheaves and the Dold–Kan adjunction](reduced-free-dold-kan-adjunction.md)

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [published source](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), section 2, the definition of $A(q)$ and $K(p,q,A)$ on page 3, and equation (2.9) in the proof of Theorem 2.4 on page 5. The standing convention is a perfect base field and separated smooth schemes.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [published source](https://www.claymath.org/library/monographs/cmim02c.pdf), Definition 3.1 (including zero negative weights and the quasi-isomorphism in weight zero), Lecture 10 for derived morphisms, Theorems 13.8 and 24.1 for strict homotopy invariance, and Proposition 14.8 with its finite-cohomological-dimension hyperext proof; Propositions 13.9–13.10 and 14.16 for Nisnevich cohomology and transfer complexes.

## Expansion

Supply the canonical coefficient identifications in every integer weight. Decompose the proof of strict homotopy invariance in Mazza–Voevodsky–Weibel Theorems 13.8 and 24.1, and the finite Nisnevich cohomological-dimension and bounded hyperext comparison used in Proposition 14.8. A definition of strictly invariant sheaves alone does not prove that these coefficient cohomology sheaves satisfy it. Establish the reduced-free/Dold–Kan lifting comparison with the unbounded injective model and its termwise-injective resolution, including the good-truncation degree-zero kernel. K-injectivity by itself does not assert termwise injectivity or this model-fibrancy conclusion.
