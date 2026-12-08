# Isotropic decomposition for additive invariants

Let $\mathcal L$ be an admissible isotropic subcategory of a Poincaré $\infty$-category $(\mathcal C,Q)$ and let $F$ be a group-like additive invariant. The hyperbolic and harmonic inclusions induce an equivalence $F(\operatorname{Hyp}(\mathcal L))\times F(\operatorname{Hlgy}(\mathcal L))\simeq F(\mathcal C,Q)$. If $\mathcal L$ is Lagrangian, the hyperbolic inclusion alone induces an equivalence.

## Proof sketch

The counit $ip\to\mathrm{id}$ defines a surgery datum on the identity in the Poincaré category of exact endofunctors. The middle term is $g(x)=\operatorname{fib}(x\simeq D_QD_Qx\to D_Q(i p D_Qx))$, where the last arrow is the dual counit, and the surgery result is $h(x)=\operatorname{cofib}(ipx\to g(x))$. It lies in the harmonic intersection. The hyperbolic projection and $h$ construct an inverse after applying $F$: one composite has the two identities and two zero maps as components, and the surgery cobordism identifies the other composite with the identity.

## Depends on

- [Admissible isotropic Poincaré subcategories](admissible-isotropic-poincare-subcategory.md)
- [The homology Poincaré category of an isotropic subcategory](isotropic-homology-poincare-category.md)
- [Group-like additive hermitian invariants](../poincare-category-constructions/group-like-additive-hermitian-invariant.md)
- [The two-sided hyperbolic adjunction](hyperbolic-forgetful-two-sided-adjunction.md)
- [The algebraic Thom isomorphism](../duality-and-forms/algebraic-thom-isomorphism.md)
- [A quadratic functor on an exact sequence](../quadratic-structures/quadratic-functor-exact-sequence-square.md)

## Proof depends on

- [The norm measures the difference of cobordant functors](../hyperbolic-norm-and-bordification/cobordism-difference-of-poincare-functors.md)
- [Surgery data and Poincare Q1 objects](../algebraic-surgery-and-null-diagrams/surgery-to-poincare-q-one-equivalence.md)

## Expansion

1. Construct the hyperbolic inclusion using the isotropic inclusion and its adjoints, and the harmonic inclusion from the quotient. Use the hyperbolic split Verdier criterion on the relevant span decomposition to identify the induced sum maps on the invariant.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Theorem 3.2.10, Construction 3.2.11 and full proof, pp. 76–77.
