# Open manifold inclusions in a well-adapted model

Let i: Mf → E satisfy Axioms A and B of a well-adapted model, and let U ⊆ M be
an open subset of a real smooth, Hausdorff, second-countable manifold without
boundary. The induced map i(U) → i(M) is a monomorphism. For every Weil algebra
W over ℝ, with S_W = Spec_R(W) and R = i(ℝ), the evaluation square

$$
\begin{array}{ccc}
 i(U)^{S_W} &\longrightarrow& i(M)^{S_W}\\
 \downarrow && \downarrow\\
 i(U)&\longrightarrow&i(M)
\end{array}
$$

is a pullback, where the vertical maps evaluate at the augmentation basepoint
of S_W. In particular, an infinitesimal map to i(M) whose basepoint lies in
this open subobject factors uniquely through it.

More specifically, choose a smooth g: M → ℝ whose nonvanishing locus is U.
The map i(U) → i(M) is the pullback of Inv(R) → R along i(g). Hence it is
formally étale, and it is an open inclusion in Kock's sense whenever E is a
topos. There, following Joyal, an **abstract étaleness notion** is a class of
maps of E that contains the isomorphisms and is closed under composition; is
stable under pullback; descends along epimorphisms (a map whose pullback
along an epimorphism is in the class is itself in it); contains both factors of the
epi–mono factorization of each member; contains g whenever g ∘ p and p are
members with p epic; contains coproduct injections and every map out of a
coproduct whose restrictions are members; and contains the diagonal
A → A ×_B A of every member A → B. The **strongly étale** maps form the
smallest such class containing Inv(R) → R, and the **open inclusions** are
the monic strongly étale maps. Pullback stability gives the conclusion. The
same conclusions hold for an open embedding of manifolds, a diffeomorphism onto
an open subset of M.

## Depends on

- [Well-adapted model](well-adapted-model.md)
- [Weil spectrum](../../kock-lawvere-axiom/spectra-of-weil-algebras/spectrum-of-a-weil-algebra.md)
- [C^n manifolds with corners](../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)

## Proof depends on

- [Open subsets as smooth localizations](../c-infinity-rings/smooth-functions-on-manifolds/open-subsets-as-smooth-localizations.md)
- [The general Kock–Lawvere axiom](../../kock-lawvere-axiom/spectra-of-weil-algebras/general-kock-lawvere-axiom.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, Theorem III.3.4 and Proposition
  III.3.5; the proof uses Propositions I.19.1–19.2 for the formal-étale
  properties. §I.17, (17.1), defines formal étaleness, and §I.19, after
  Proposition 19.3, gives Joyal's stability properties (i)–(vii), strongly
  étale maps and open inclusions.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
