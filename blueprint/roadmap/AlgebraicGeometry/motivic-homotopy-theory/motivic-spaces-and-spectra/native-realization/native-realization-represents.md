# Representability of reduced Nisnevich motivic cohomology

Let $k$ be a perfect field and let $\mathcal C$ be the category of Nisnevich sheaves of abelian groups on its smooth separated finite-type site. Fix the canonical coefficient complexes $V(q)=\mathbb Z(q)\otimes V$ for all abelian groups $V$ and integer weights $q$, taking $V(q)=0$ for $q<0$ and using the canonical quasi-isomorphism $V(0)\simeq V[0]$. A specified realization $C_q(V)$ is used with its source-compatible derived identification with $V(q)$.

Choose any functorial K-injective resolution $\eta_C:C\to I(C)$ and form
$K_I(p,q,V)=U\Gamma\tau_{\leq0}(I(C_q(V))[p])$. For every pointed simplicial presheaf $X$ and every $p,q\in\mathbb Z$, the evaluation-and-augmentation comparison is a bijection

$$
\operatorname{Hom}_{H_\bullet(k)}(X,K_I(p,q,V))
\xrightarrow{\ \rho_{X,p,q,V}\ }
\operatorname{Hom}_{D(\mathcal C)}(N\widetilde{\mathbb Z}X,C_q(V)[p]),
\qquad
\rho([a])=[\eta_{C_q(V)}]^{-1}[p]\circ[\epsilon]\circ[N\widetilde{\mathbb Z}(a)].
$$

The right-hand group is reduced Nisnevich hypercohomology of $X$ with coefficients $V(q)$ under the specified derived identification. For $X=T_+$ with $T$ smooth, it is the ordinary group $H^p_{\mathrm{Nis}}(T,V(q))$. This covers pointed simplicial sheaves as a special case of pointed simplicial presheaves.

Any family of comparison maps satisfying this same formula on all pointed maps $a$ is this bijection; bijectivity does not require a separate naturality axiom on that family.

## Proof sketch

For a termwise-injective K-injective representative, the Eilenberg–MacLane object is motivically fibrant. Every pointed simplicial presheaf is cofibrant in the local injective model, so homotopy-category morphisms into this object are simplicial homotopy classes of pointed maps. The reduced-free/Dold–Kan adjunction identifies those classes with chain-homotopy classes into the resolved complex. K-injectivity computes the derived Hom group, and the evaluation counit gives exactly the displayed map.

For an arbitrary K-injective $I(C)$, apply the termwise-injective construction to $I(C)$ itself. Its quasi-isomorphism to the resulting K-injective complex is a chain homotopy equivalence. Shifts, good truncation and Dold–Kan carry it and its inverse homotopies to a simplicial homotopy equivalence. Thus every morphism into $K_I$ is represented by a pointed map, and the evaluation formula transports the bijection. Agreement on all such maps determines any normalized family uniquely. Degreewise Nisnevich sheafification extends the sheaf formula to presheaves and gives the same reduced free sheaf complex.

## Depends on

- [Localization of the Eilenberg–MacLane comparison](native-localization-comparison.md)

## Proof depends on

- [Motivic fibrancy of Eilenberg–MacLane sheaves](motivic-eilenberg-maclane-fibrancy.md)
- [Reduced free sheaves and the Dold–Kan adjunction](reduced-free-dold-kan-adjunction.md)
- [Termwise-injective resolutions of Nisnevich coefficient complexes](termwise-injective-motivic-resolution.md)
- [Quasi-isomorphisms of K-injective complexes](../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/k-injective-quasi-isomorphism-homotopy-equivalence.md)

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [published source](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), section 2, the definition of $A(q)$ and $K(p,q,A)$ on page 3, and equation (2.9) in the proof of Theorem 2.4 on page 5. The standing convention is a perfect base field and separated smooth schemes.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [published source](https://www.claymath.org/library/monographs/cmim02c.pdf), Definition 3.1 (including zero negative weights and the quasi-isomorphism in weight zero), Lecture 10 for derived morphisms, Theorems 13.8 and 24.1 for strict homotopy invariance, and Proposition 14.8 with its finite-cohomological-dimension hyperext proof; Propositions 13.9–13.10 and 14.16 for Nisnevich cohomology and transfer complexes.

## Expansion

Construct the functorial termwise-injective K-injective representative on all unbounded coefficient complexes, with its natural monomorphic quasi-isomorphism. Apply it to an arbitrary K-injective representative and prove the resulting quasi-isomorphism is a chain homotopy equivalence. Supply the shift, good-truncation and Dold–Kan compatibility used above.

The unbounded model needs Smith recognition, local presentability, a set generating monomorphisms, accessibility of quasi-isomorphisms and the solution-set arguments. Its existence is not supplied by the homotopy-equivalence theorem or by a bounded-below replacement. Also construct the coefficient identifications with $V(q)$ and the normalized reduced-free/Dold–Kan evaluation for the specified systems in every integer weight and degree. These full-scope obligations remain until their construction packages are linked and proved.
