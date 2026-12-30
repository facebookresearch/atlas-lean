# Semistable forms of a polarized abelian variety are finite in number

Let $K$ be a number field with algebraic closure $\overline{K}$, and let $(A_0, \lambda_0)$ be a
[polarized](rigidity-line-bundles-and-duality/polarization.md)
[abelian variety](abelian-schemes/abelian-scheme.md) over $\overline{K}$. Consider the polarized abelian
varieties $(A, \lambda)$ over $K$ such that

- $(A, \lambda)_{\overline{K}}$ is isomorphic to $(A_0, \lambda_0)$, and
- $A$ has [semistable reduction](semistable-reduction-theorem.md) at every finite place of $K$.

They fall into finitely many isomorphism classes of polarized abelian varieties over $K$.

An isomorphism $(A, \lambda) \to (A', \lambda')$ is an isomorphism $\varphi \colon A \to A'$ of abelian
varieties with $\varphi^\vee \circ \lambda' \circ \varphi = \lambda$. The condition on the reduction cannot
be dropped: the quadratic twists of an elliptic curve over $K$, with their principal polarizations, are
isomorphic over $\overline{K}$ and fall into infinitely many isomorphism classes over $K$.

## Depends on

- [Polarization](rigidity-line-bundles-and-duality/polarization.md)
- [Abelian scheme](abelian-schemes/abelian-scheme.md), for abelian varieties
- [Semistable reduction theorem for abelian varieties](semistable-reduction-theorem.md), for semistable
  reduction over a discrete valuation ring

## Proof depends on

- [The automorphism group of a polarized abelian variety is finite](rigidity-line-bundles-and-duality/automorphisms-of-a-polarized-abelian-variety.md)
- [Néron model of an abelian variety](neron-model.md), for the extension of homomorphisms
- [Semistable reduction theorem for abelian varieties](semistable-reduction-theorem.md), for the identity
  component of the Néron model of a semistable abelian variety, which commutes with finite extensions of
  the field
- [Krull's intersection theorem for finitely generated modules over a Noetherian local ring](../../RingTheory/local-rings/adic-and-derived-completion/krull-intersection-theorem.md),
  for the injectivity of the specialization of homomorphisms
- [Ramification index one and the inertia field](../../RingTheory/ramification/decomposition-and-inertia-groups/ramification-idx-eq-one-iff-le-inertia-f.md)
- [Unramified primes are those not dividing the discriminant](../../RingTheory/ramification/different-and-discriminant-ideals/is-unramified-in-iff-not-dvd-discriminan.md)
- [Tower formula for discriminant ideals](../../RingTheory/ramification/different-and-discriminant-ideals/discriminant-ideal-tower.md)
- [Absolute norm of the discriminant ideal of a number field](../../NumberTheory/algebraic-number-theory/discriminants-ramification/discriminants-of-number-fields/abs-norm-discriminant-ideal.md)
- [Hermite's theorem on number fields of bounded discriminant](../../NumberTheory/algebraic-number-theory/discriminants-ramification/discriminants-of-number-fields/finitely-many-number-fields-of-bounded-discriminant.md)

## Expansion

A good expansion has pages for:

- the rigidity statement that a homomorphism between semi-abelian schemes over a discrete valuation ring is
  zero if it is zero on the special fibre;
- its consequence that an isomorphism over $\overline{K}$ between two polarized abelian varieties over $K$
  with semistable reduction at every finite place is defined over an extension of $K$ that is unramified at
  every finite place;
- the count of the forms that become isomorphic over one finite Galois extension of $K$, by maps from the
  Galois group to the finite automorphism group.

## Sources

- The statement in this form and its proof are derived here; the definition of semistable reduction and
  the behaviour of Néron models under finite extensions are those of the page on the semistable reduction
  theorem.
