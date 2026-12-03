# Torsors under a finite group and first étale cohomology

Let $X$ be a scheme and $M$ a finite group, also written $M$ for the constant sheaf it defines on
$X_{\mathrm{et}}$. An *$M$-torsor* on $X_{\mathrm{et}}$ is a sheaf of sets $P$ on $X_{\mathrm{et}}$
with a right action of $M$ such that $P(U_i)$ is nonempty for the members $U_i$ of some étale
covering $(U_i \to X)_i$, and such that for every étale $U \to X$ and every $s \in P(U)$ the map
$M|_U \to P|_U$, $m \mapsto s m$, is an isomorphism.

1. (Representability.) Every $M$-torsor is represented by a finite étale covering $P \to X$ with a
   right action of $M$ over $X$ that is simply transitive on every geometric fibre, a Galois
   covering of $X$ with group $M$, and every such covering represents an $M$-torsor.
2. (Classes.) Let $M$ be commutative. Choose an étale covering $(U_i \to X)_i$ and sections
   $s_i \in P(U_i)$, and let $m_{ij} \in M(U_i \times_X U_j)$ be the elements with
   $s_i m_{ij} = s_j$. The $m_{ij}$ form a Čech 1-cocycle, whose class in the first Čech
   cohomology group of $X_{\mathrm{et}}$ with coefficients in $M$, which is
   $H^1(X_{\mathrm{et}}, M)$, depends only on the isomorphism class of $P$. This defines a bijection
   from the set of isomorphism classes of $M$-torsors onto $H^1(X_{\mathrm{et}}, M)$.
3. (Naturality.) For a morphism of schemes $g \colon Y \to X$, the inverse image
   $g^* \colon H^1(X_{\mathrm{et}}, M) \to H^1(Y_{\mathrm{et}}, M)$, through the identification of
   $g^{-1} M$ with the constant sheaf $M$ on $Y_{\mathrm{et}}$, sends the class of $P$ to the class
   of $P \times_X Y$, with the induced action. For a homomorphism $f \colon M \to M'$ of commutative
   finite groups, the map $f_* \colon H^1(X_{\mathrm{et}}, M) \to H^1(X_{\mathrm{et}}, M')$ sends the
   class of $P$ to the class of $P \times^M M'$, the quotient of $P \times M'$ by
   $(p m, m') \sim (p, f(m) m')$, on which $M'$ acts on the right.

In particular, for an automorphism $s$ of a commutative $M$, the covering $P$ with $m$ acting as
$p \mapsto p \, s(m)$ is an $M$-torsor $P^s$ with class $(s^{-1})_*[P]$: the map
$p \mapsto [p, 1]$ from $P$ to $P \times^{M, s^{-1}} M$ sends $p \, s(m)$ to $[p, 1] m$.

These statements are for any scheme $X$. Milne's notes assume schemes locally noetherian (p. 4);
over an arbitrary base, 1 rests on the effectivity of descent for schemes affine over the base, on
which SGA 1, XI, §4 builds its principal bundles over any base scheme, and 2 comes from Lemma 21.4.3
of the Stacks Project, which identifies the isomorphism classes of torsors under an abelian sheaf on
any site with its first cohomology.

## Expansion

This node is still to be broken down. A good expansion states and links:

- that the torsors split by a given étale covering correspond to the first Čech cohomology classes
  for that covering (Milne, *Lectures on Étale Cohomology*, Proposition 11.1), and that first Čech
  cohomology on $X_{\mathrm{et}}$ is first cohomology (the same notes, Proposition 10.6, for the
  locally noetherian schemes of those notes); for any site and any abelian sheaf, the isomorphism
  classes of torsors are in canonical bijection with the first cohomology (Stacks Project, Lemma
  21.4.3);
- the descent of the trivial torsors $M \times U_i$, finite étale over $U_i$, to a finite étale
  covering of $X$, by the effectivity of faithfully flat descent for schemes affine over the base,
  the fact on which Grothendieck builds his principal bundles under affine flat group schemes (SGA
  1, XI, Corollaire 4.3 and the remarks after it);
- the compatibility of the cocycle description with inverse images along morphisms of schemes and
  with the change of group along homomorphisms $M \to M'$, as for principal bundles (SGA 1, XI,
  the construction of associated bundles before Définition 4.4).

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  finite étale coverings

## Sources

- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: the standing assumption that schemes are
  locally noetherian, p. 4; Proposition 10.6, p. 73; §11, the definition of principal homogeneous
  spaces, p. 76, Proposition 11.1, p. 77, Remark 11.2 and Example 11.3 (Galois coverings with a
  finite group $G$ are the principal homogeneous spaces for the constant sheaf $G$), p. 78.
- The Stacks Project, Tag 03AJ (Lemma 21.4.3), <https://stacks.math.columbia.edu/tag/03AJ>.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé XI, the opening of §4, p. 225 (a base scheme $S$ with no further hypothesis), Définition
  4.1, p. 226, Proposition 4.2 and Corollaire 4.3, p. 227, the associated
  bundles, functorial in the group and compatible with any base change, and Définition 4.4, p. 228,
  and §5, pp. 230–231 (for a connected base, a principal bundle under a finite constant group is a
  principal covering, classified by the continuous homomorphisms from $\pi_1$ up to conjugation).
- J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980: III 4.3, as cited by Milne,
  *Lectures on Étale Cohomology*, p. 78 (not read).
