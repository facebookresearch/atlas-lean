# Left-invariant vector fields form the Lie algebra

Let $\mathcal E$ be a topos with a commutative ring object $R$ satisfying the
generalized Kock–Lawvere axiom for infinitesimal spaces cut out of $D_k(n)$
by finitely many polynomial equations. Put $D=\{d\in R:d^2=0\}$. All
constructions and identities are internal and uniform in parameters.

For a microlinear group $G$, define $X_\xi(g,d)=g\xi(d)$ for $\xi\in T_eG$.
The assignment $\xi\mapsto X_\xi$ is an $R$-linear bijection onto the fields
satisfying $X(hg,d)=hX(g,d)$, with inverse $X\mapsto X(e,-)$.

It preserves brackets:

$$
[X_\xi,X_\eta](g,d_1d_2)
=g\xi(d_1)\eta(d_2)\xi(d_1)^{-1}\eta(d_2)^{-1}
=X_{[\xi,\eta]}(g,d_1d_2).
$$

Uniqueness in Property W gives equality of fields. Hence the left-invariant
fields form a Lie algebra isomorphic to $T_eG$. Injectivity of the
directional-derivative representation of all fields is not needed here.

## Depends on

- [The Lie algebra of a microlinear group](lie-algebra-of-a-group.md)
- [Vector field](../../microlinearity-and-tangent-bundles/vector-fields-and-infinitesimal-transformations/vector-field.md)
- [Lie bracket of vector fields](../../microlinearity-and-tangent-bundles/lie-bracket-of-vector-fields/lie-bracket-of-vector-fields.md)
- [Microlinear groups](microlinear-group.md)
- [MR microlinearity gives Property W](mr-microlinear-il-w.md)
- [MR microlinearity supplies infinitesimal linearity](../../connections-and-metric-geometry/bundle-connections-and-curvature/supporting-results/mr-microlinear-implies-infinitesimal-linear.md)

## Proof depends on

- [T_e G is a Lie algebra](lie-algebra-axioms.md)

## Sources

- Anders Kock, *Formal manifolds and synthetic theory of jet bundles*,
  Cahiers de Topologie et Géométrie Différentielle 21(3) (1980), 227–246, §3, Propositions 3.1–3.2, the invariant-field construction for a one-object groupoid.
  [Published article](https://tildeweb.au.dk/au76680/FMSTJB.pdf).

- Ieke Moerdijk and Gonzalo E. Reyes, *Models for Smooth Infinitesimal Analysis*,
  Springer (1991), §V.1, Propositions 1.2–1.4 and Theorem 1.6.
  [Source](https://doi.org/10.1007/978-1-4757-4143-8).

- Exercise pointer: A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, §I.9, Exercises 9.2–9.3.
  [Author's copy](https://users-math.au.dk/kock/sdg99.pdf).

The invariant-field construction is specialized to a one-object groupoid;
the opposite-group convention gives the left-invariant fields stated above.
