# The étale fundamental group and first étale cohomology with finite coefficients

Let $X$ be a connected scheme and $\bar x$ a geometric point of $X$, with values in an algebraically
closed field. For a finite étale covering $Y \to X$ write $F(Y) = Y_{\bar x}$ for its geometric fibre
over $\bar x$, the set of lifts of $\bar x$ to $Y$; this is the fibre functor $F$ on finite étale
coverings of $X$. The étale fundamental group $\pi_1(X, \bar x)$ is the group of automorphisms of $F$,
the [arithmetic fundamental group](../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md),
with the profinite topology given by its action on the finite sets $F(Y)$; it acts continuously on the
left on each $F(Y)$.

1. (Classification of coverings.) The functor $Y \mapsto F(Y)$ is an equivalence from the category
   of finite étale coverings of $X$ to the category of finite discrete sets with a continuous action
   of $\pi_1(X, \bar x)$. In particular, since an equivalence preserves finite coproducts, a nonempty
   covering $Y$ is connected exactly when $\pi_1(X, \bar x)$ acts transitively on $F(Y)$.
2. (First cohomology.) Let $M$ be a finite abelian group, regarded as a constant sheaf on the étale
   site $X_{\mathrm{et}}$. There is an isomorphism
   $H^1(X_{\mathrm{et}}, M) \cong \operatorname{Hom}_{\mathrm{cont}}(\pi_1(X, \bar x), M)$, natural in
   $M$, which sends the class of an $M$-torsor $P \to X$, a finite étale covering with an action of
   $M$ over $X$ that is simply transitive on every geometric fibre, to the homomorphism $\rho$ with
   $\gamma p = p \cdot \rho(\gamma)$ for all $\gamma \in \pi_1(X, \bar x)$ and $p \in F(P)$; the
   element $\rho(\gamma)$ does not depend on $p$, since the two actions on $F(P)$ commute and $M$ is
   commutative.

So the continuous homomorphisms $\pi_1(X, \bar x) \to M$ classify the Galois coverings of $X$ with
group $M$, the form in which Milne uses 2 for abelian varieties and Jacobians.

Milne's notes assume schemes locally noetherian (p. 4). For any connected scheme, 1 is Theorem
58.6.2 of the Stacks Project, and SGA 1, XI, §5 deduces from that classification of finite étale
coverings a bijection, functorial in the group, between the classes of principal bundles under a
finite constant group and the continuous homomorphisms from $\pi_1$ up to conjugation (p. 231); so
the same deduction gives 2 for every connected scheme.

For 1, the finite étale coverings of $X$ with the fibre functor $F$ form a Galois category, and $F$ is
an equivalence onto the finite sets with a continuous action of $\operatorname{Aut}(F)$
([Finite étale coverings form a pre-Galois category with a fibre functor](galois-category-of-finite-etale-coverings/finite-etale-coverings-form-a-pre-galois-category.md)
and [A Galois category is equivalent to finite continuous Aut(F)-sets](galois-category-of-finite-etale-coverings/galois-category-equivalence.md)).
A nonempty finite set with a continuous action is a coproduct of two nonempty such sets exactly
when the action is not transitive, and a covering is connected exactly when it is not a coproduct
of two nonempty coverings, its open and closed subschemes being again finite étale over $X$.

For 2, the classes in $H^1(X_{\mathrm{et}}, M)$ are the isomorphism classes of $M$-torsors, each
represented by a finite étale covering with an action of $M$ that is simply transitive on the
geometric fibres, and the change of group along a homomorphism $f \colon M \to M'$ sends $P$ to
$P \times^M M'$
([Torsors and first cohomology](torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md),
[Torsors under a finite group are represented by Galois coverings](torsors-and-first-etale-cohomology/torsors-are-represented-by-galois-coverings.md)
and [Change of group for torsor classes](torsors-and-first-etale-cohomology/change-of-group-for-torsor-classes.md)).
Under 1, an $M$-torsor $P$ is the same as the finite set $F(P)$ with a continuous left action of
$\pi_1(X, \bar x)$ and a simply transitive right action of $M$ commuting with it. Such a set has the
homomorphism $\rho$ of 2, continuous as the action is, and an isomorphism of torsors does not change
$\rho$. Conversely a continuous homomorphism $\rho$ makes $M$, with $\gamma$ acting by
$m \mapsto \rho(\gamma) m$ and $M$ acting by right translation, such a set, whose homomorphism is
$\rho$, and for any $p \in F(P)$ the map $m \mapsto p \, m$ is an isomorphism from it onto $F(P)$, so
the map is bijective.
The fibre of $P \times^M M'$ is $F(P) \times^M M'$, with homomorphism $f \circ \rho$, which is the
naturality in $M$.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for finite
  étale coverings
- [Arithmetic Fundamental Group](../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md),
  for $\pi_1(X, \bar x)$ as the automorphism group of the fibre functor
- [Fibre Automorphism Topology](../../not-yet-classified/etale-fibre-frobenius/fibre-automorphism-topology.md),
  for the profinite topology on $\pi_1(X, \bar x)$
- [Torsors under a sheaf of modules](torsors-and-first-etale-cohomology/torsors-under-a-sheaf-of-modules.md),
  for $M$-torsors
- [The torsor of a Galois covering](torsors-and-first-etale-cohomology/torsor-of-a-galois-covering.md),
  for the $M$-torsor of a finite étale covering with an action of $M$
- [The class of a torsor](torsors-and-first-etale-cohomology/class-of-a-torsor.md), for the classes
  of $M$-torsors in $H^1(X_{\mathrm{et}}, M)$

## Proof depends on

- [Finite étale coverings form a pre-Galois category with a fibre functor](galois-category-of-finite-etale-coverings/finite-etale-coverings-form-a-pre-galois-category.md),
  for the Galois category of 1
- [A Galois category is equivalent to finite continuous Aut(F)-sets](galois-category-of-finite-etale-coverings/galois-category-equivalence.md),
  for the equivalence of 1
- [The arithmetic fundamental group is the automorphism group of the fibre functor](galois-category-of-finite-etale-coverings/arithmetic-fundamental-group-is-aut-of-the-fibre-functor.md),
  for $\pi_1(X, \bar x)$ as the group of that equivalence
- [Connected finite étale coverings](galois-category-of-finite-etale-coverings/connected-finite-etale-coverings.md),
  for the connected coverings as the connected schemes
- [Torsors and first cohomology](torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md),
  for the classes in $H^1(X_{\mathrm{et}}, M)$ as the isomorphism classes of torsors
- [Torsors under a finite group are represented by Galois coverings](torsors-and-first-etale-cohomology/torsors-are-represented-by-galois-coverings.md),
  for torsors represented by Galois coverings
- [Change of group for torsor classes](torsors-and-first-etale-cohomology/change-of-group-for-torsor-classes.md),
  for the change of group

## Sources

- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013), <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: the standing assumption that schemes are locally noetherian, p. 4; §3, the definition of $\pi_1(X, \bar x)$ as $\varprojlim_i \operatorname{Aut}_X(X_i)$ and Theorem 3.1, p. 27; §11, its opening
  paragraph, p. 76, Proposition 11.1, p. 77, and Example 11.3, p. 78 (for a connected $X$, a
  canonical isomorphism
  $H^1(X_{\mathrm{et}}, G) \cong \operatorname{Hom}_{\mathrm{conts}}(\pi_1(X, \bar x), G)$, used here
  for a finite abelian group $G$).
- The Stacks Project, Section 58.6 (Tag 0BQ8), <https://stacks.math.columbia.edu/tag/0BQ8>:
  Definition 58.6.1 (Tag 0BNC), $\pi_1(X, \bar x) = \operatorname{Aut}(F_{\bar x})$ for a connected
  scheme $X$, with the profinite topology of Lemma 58.3.1 (Tag 0BMR), and Theorem 58.6.2 (Tag 0BND),
  the equivalence between finite étale coverings of $X$ and finite $\pi_1(X, \bar x)$-sets; and Tag
  0BNB (Lemma 58.5.5) and its proof, <https://stacks.math.columbia.edu/tag/0BNB>.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter III, §9, its first paragraph, p. 113 (for a finite abelian group $M$, the
  continuous homomorphisms $\pi_1(V, P) \to M$ classify the Galois coverings of $V$ with group $M$),
  and the proof of Corollary 9.6, p. 115, which uses
  $H^1(V_{\mathrm{et}}, \mathbb{Z}/n\mathbb{Z}) = \operatorname{Hom}(\pi_1(V, P), \mathbb{Z}/n\mathbb{Z})$.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé V, §7, p. 115 (a covering is connected exactly when $\pi_1$ acts transitively on its
  fibre); Exposé XI, §5, pp. 230–231 (principal coverings with a finite group and homomorphisms from
  $\pi_1$).
- J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980: I §5 and III §4, as cited by
  Milne, *Abelian Varieties*, pp. 113 and 115 (not read).
