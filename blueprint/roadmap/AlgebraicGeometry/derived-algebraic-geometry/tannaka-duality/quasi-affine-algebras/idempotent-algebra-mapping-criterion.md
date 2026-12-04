# Maps from an idempotent algebra are uniquely determined by its acyclic fibre

Let B→A be an idempotent commutative algebra map in D_qc(X), so A⊗_B A≃A, and put Γ=fib(B→A). For a commutative B-algebra T, $Map_{CAlg_B}(A,T)$ is empty or contractible; it is nonempty exactly when Γ⊗_B T≃0.

## Proof sketch

The fold map A⊗_B A→A is an equivalence, so the Yoneda mapping-space diagonal shows B→A is an epimorphism and its algebra mapping fibres are (-1)-truncated. If Γ⊗T vanishes, the unit T→T⊗_B A is an equivalence; its inverse and the other coprojection give A→T. Conversely an A-algebra T satisfies T⊗_B A≃T by idempotence and tensor associativity, so Γ⊗T vanishes. All choices of the algebra map are then contractible.

## Depends on

- [Compact localization of a commutative algebra object](compact-localization-of-commutative-algebra.md)
- [Commutative algebras in a symmetric monoidal infinity-category](../../../../CategoryTheory/monoidal-categories/higher-algebra/infinity-operads/commutative-algebras/commutative-algebra-infinity-category.md)
- [Derived relative tensor product](../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/tensor-products-and-bimodules/relative-tensor-product.md)

## Proof depends on

- [The higher Yoneda embedding is fully faithful](../../../../CategoryTheory/higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)
- [Exactness of stable mapping spectra](../../../../CategoryTheory/higher-categories/stable-infinity-categories/mapping-spectrum-exactness.md)

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Lemma2.5 and proof of Lemma2.6, full algebra mapping-space and acyclic-fibre criterion.
