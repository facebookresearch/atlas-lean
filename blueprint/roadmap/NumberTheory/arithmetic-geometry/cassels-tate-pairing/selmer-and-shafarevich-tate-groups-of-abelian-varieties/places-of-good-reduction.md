# Places of good reduction

Let $K$ be a number field, $A$ an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$, and $v$ a finite
place of $K$ at which $A$ has good reduction. Let $K_v$ be the completion, $K_v^{\mathrm{un}} \subseteq \bar K_v$ its maximal
unramified extension, $G_v = \operatorname{Gal}(\bar K_v/K_v)$ and $I_v = \operatorname{Gal}(\bar K_v/K_v^{\mathrm{un}})$ the inertia
group, with $\bar K \to \bar K_v$ the fixed embedding of
[The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md). Then

$$H^1(G_v/I_v, A(K_v^{\mathrm{un}})) = 0.$$

This is the last sentence of Milne's Proposition I.3.8 ("In particular, if $A$ has good reduction, then
$H^1(G/I, A(K^{\mathrm{un}})) = 0$", p. 47), read for $A$ over the local field $K_v$. Milne proves more: for any abelian
variety $A$ over $K_v$ with Néron model $\mathcal{A}$ over the ring of integers $R$,
$H^1(G_v/I_v, A(K_v^{\mathrm{un}})) = H^1(G_v/I_v, \pi_0(\mathcal{A}_0))$, where $\mathcal{A}_0$ is the closed fibre and $\pi_0$ its
group of connected components, which is trivial when $A$ has good reduction. His proof: Hensel's lemma makes the reduction
map $\mathcal{A}(R^{\mathrm{un}}) \to \mathcal{A}_0(k^s)$ surjective, which gives
$0 \to \mathcal{A}^\circ(R^{\mathrm{un}}) \to \mathcal{A}(R^{\mathrm{un}}) \to \pi_0(\mathcal{A}_0) \to 0$ with
$\mathcal{A}(R^{\mathrm{un}}) = A(K_v^{\mathrm{un}})$; a class of $H^1(G_v/I_v, \mathcal{A}^\circ(R^{\mathrm{un}}))$ is represented by an
$\mathcal{A}^\circ$-torsor whose special fibre has a point by Lang's lemma for connected algebraic groups over finite fields, and
then the torsor has a point over $R$ by Hensel's lemma; and $H^2(G_v/I_v, \mathcal{A}^\circ(R^{\mathrm{un}})) = 0$ because $G_v/I_v$
has cohomological dimension $1$. His Remark I.3.9, p. 47, only observes that the proof becomes much simpler when $A$ has
good reduction; it states no further result.

The node also covers the local form of the reduction lemma at such a place $v$ not above a prime dividing an integer
$m \ge 1$, which the pages that choose points in $A(K_v^{\mathrm{un}})$ at places of good reduction use:
$A[m](\bar K) \subseteq A(K_v^{\mathrm{un}})$, and multiplication by $m$ is surjective on $A(K_v^{\mathrm{un}})$. Milne does not
state this local form separately. It is his argument for the reduction lemma (Lemma I.6.1), run over the ring of integers
of $K_v$: $A$ extends to an abelian scheme over it, on which multiplication by $m$ is finite étale, so that the inverse
images of $0$ and of a point of $A(K_v^{\mathrm{un}})$ split over $K_v^{\mathrm{un}}$; he uses it in this form in the proof of
the inflation sequences, citing (6.1). The node therefore stays marked to break down.

## Expansion

This node is still to be broken down. A good expansion states and links:

- Lang's lemma: a torsor under a connected algebraic group over a finite field has a rational point (Milne cites Serre
  1959, VI.4);
- Hensel's lemma for smooth schemes over a henselian discrete valuation ring, through which a point of the special fibre
  lifts, and the surjectivity of $\mathcal{A}(R^{\mathrm{un}}) \to \mathcal{A}_0(k^s)$;
- the vanishing of $H^2(G_v/I_v, \mathcal{A}^\circ(R^{\mathrm{un}}))$ from that of $H^2(G_v/I_v, \mathcal{A}^\circ(R^{\mathrm{un}}/\mathfrak{m}^n))$ for all $n$;
- the local form of the reduction lemma over the ring of integers of $K_v$, as its own page, with the sources that
  settle it.

## Depends on

- [The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md), for the fixed embeddings and the local groups
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for good reduction
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for $A[m]$ in the local form of the reduction lemma

## Proof depends on

- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the Néron model $\mathcal{A}$, its identity component and its special fibre
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for multiplication by $m$ as a finite étale map of abelian schemes when $m$ is invertible (its item 2)
- [Cohomology of torsion-free procyclic groups](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-of-torsion-free-procyclic-groups.md), for the cohomology of $G_v/I_v \cong \hat{\mathbb{Z}}$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Proposition 3.8 and its proof, pp. 46–47, with the conventions of §3, p. 40 ($K$ complete with respect to a
  discrete valuation, with finite residue field), for the statement, which is the last sentence of Proposition 3.8, p. 47;
  Remark 3.9, p. 47; Lemma 6.1 and its proof, p. 73, and the proof of Proposition 6.5, p. 76 ("The closure of $K_f$ in
  $K_v^s$ is $K_v(m^{-1}c_v)$, which is unramified by (6.1)"), for the local form of the reduction lemma.
- J.-P. Serre, 1959, VI.4 (Lang's lemma), as cited by Milne, p. 47; not read.
