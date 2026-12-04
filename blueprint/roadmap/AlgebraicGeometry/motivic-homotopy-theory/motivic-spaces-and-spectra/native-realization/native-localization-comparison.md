# Localization of the Eilenberg–MacLane comparison

Let $k$ be a perfect field, $\mathcal C$ the category of Nisnevich sheaves of abelian groups on the smooth separated finite-type site, and $H_\bullet(k)$ the pointed Nisnevich $\mathbb A^1$-homotopy category. Fix the coefficient complexes $V(q)=\mathbb Z(q)\otimes_{\mathbb Z}V$ for every abelian group $V$ and $q\in\mathbb Z$, with $V(q)=0$ for $q<0$ and the canonical quasi-isomorphism $V(0)\simeq V[0]$. More generally, use specified coefficient complexes $C_q(V)$ with source-compatible identifications with these complexes in $D(\mathcal C)$.

Let $\eta_C:C\to I(C)$ be any functorial K-injective replacement by quasi-isomorphisms. For every $p,q\in\mathbb Z$ define

$$
K_I(p,q,V)=U\Gamma\tau_{\leq0}(I(C_q(V))[p]),
\qquad C_*(X)=N\widetilde{\mathbb Z}X
$$

with normalized chains placed in nonpositive cochain degrees. The reduced-free/Dold–Kan counit $\epsilon:C_*(K_I(p,q,V))\to I(C_q(V))[p]$ induces a well-defined comparison

$$
\rho_{X,p,q,V}:\operatorname{Hom}_{H_\bullet(k)}(X,K_I(p,q,V))
\longrightarrow
\operatorname{Hom}_{D(\mathcal C)}(C_*(X),C_q(V)[p])
$$

for every pointed simplicial presheaf $X$, characterized on every pointed map $a:X\to K_I(p,q,V)$ by

$$
\rho([a])=[\eta_{C_q(V)}]^{-1}[p]\circ[\epsilon]\circ[C_*(a)].
$$

For a pointed smooth scheme $T_+$, the target is $H^p_{\mathrm{Nis}}(T,C_q(V))$; for general pointed $X$ this Hom group defines its reduced derived Nisnevich cohomology.

## Construction

Use a termwise-injective K-injective representative to compute the derived evaluation. The canonical coefficient complexes are $\mathbb A^1$-local in the derived Nisnevich category, so this cohomology functor inverts the motivic weak equivalences. The evaluation consequently descends through the homotopy-category localization. For a general K-injective representative, resolve that representative termwise injectively and use the K-injective homotopy-equivalence comparison; its good-truncation/Dold–Kan map transports the same evaluation formula.

## Depends on

- [A normalized realization comparison system](../../../not-yet-classified/motivic-realization-comparisons/representability-map.md)
- [Reduced free sheaves and the Dold–Kan adjunction](reduced-free-dold-kan-adjunction.md)

## Proof depends on

- [Motivic fibrancy of Eilenberg–MacLane sheaves](motivic-eilenberg-maclane-fibrancy.md)
- [Termwise-injective resolutions of Nisnevich coefficient complexes](termwise-injective-motivic-resolution.md)
- [Quasi-isomorphisms of K-injective complexes](../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/k-injective-quasi-isomorphism-homotopy-equivalence.md)

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [published source](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), section 2, the definition of $A(q)$ and $K(p,q,A)$ on page 3, and equation (2.9) in the proof of Theorem 2.4 on page 5. The standing convention is a perfect base field and separated smooth schemes.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [published source](https://www.claymath.org/library/monographs/cmim02c.pdf), Definition 3.1 (including zero negative weights and the quasi-isomorphism in weight zero), Lecture 10 for derived morphisms, Theorems 13.8 and 24.1 for strict homotopy invariance, and Proposition 14.8 with its finite-cohomological-dimension hyperext proof; Propositions 13.9–13.10 and 14.16 for Nisnevich cohomology and transfer complexes.

## Expansion

Construct the specified coefficient identifications with $V(q)$ in every integer weight, compatible with the differential, coefficient maps and shifts; prove the derived Nisnevich $\mathbb A^1$-locality they use. Supply the functorial unbounded termwise-injective replacement and the homotopy/truncation/Dold–Kan transport for arbitrary K-injective replacements. A collection of coefficient functors or a collection of descended maps alone does not establish these identifications or descent.
