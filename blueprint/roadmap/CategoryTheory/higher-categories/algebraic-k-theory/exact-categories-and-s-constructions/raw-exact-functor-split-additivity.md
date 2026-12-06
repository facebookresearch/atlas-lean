# Raw exact-functor K-theory is split additive

For a raw split-exact sequence $\mathcal B\to\mathcal C\to\mathcal D$ and any small
stable $\mathcal A$, restriction and the right-adjoint splittings induce an equivalence
$K(Fun^{ex}(\mathcal C,\mathcal A))\simeq K(Fun^{ex}(\mathcal B,\mathcal A))\oplus
K(Fun^{ex}(\mathcal D,\mathcal A))$. The target $\mathcal A$ need not be idempotent
complete.

## Proof sketch

Precomposition with fi→id_C→jg is a pointwise cofiber sequence of exact endofunctors of
Fun_exact(C,A). Its endpoint functors factor through Fun_exact(B,A) and Fun_exact(D,A);
the adjunction identities supply the inverse restriction and section maps. Waldhausen
functor additivity proves the equivalence directly, without identifying all compact
modules with objects of the raw target.

## Depends on

- [Split-exact sequences of raw stable infinity-categories](../noncommutative-motives/additive-motives/raw-split-exact-sequence.md)
- [Connective K-theory of a small stable infinity-category](../stable-categorical-k-theory/categorical-k-invariants/connective-k-theory-of-stable-categories.md)
- [Exact Functor Category](../../../../Topology/not-yet-classified/stable-infinity-category-models/exact-functor-category.md)

## Proof depends on

- [Waldhausen additivity before Morita normalization](raw-waldhausen-additivity.md)

## Sources

- A. Blumberg, D. Gepner and G. Tabuada, A universal characterization of higher algebraic K-theory, Geometry & Topology 17 (2013), 733–838, DOI 10.2140/gt.2013.17.733 — [checked edition](https://msp.org/gt/2013/17-2/gt-v17-n2-p03-s.pdf), Proposition 5.26; proof of Theorem 9.9 using the raw target Fun_exact(B, A).
- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), V Theorem 1.2.
