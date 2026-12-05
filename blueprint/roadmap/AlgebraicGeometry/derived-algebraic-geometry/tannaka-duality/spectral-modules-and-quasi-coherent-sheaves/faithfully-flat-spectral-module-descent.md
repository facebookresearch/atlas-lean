# Faithfully flat descent of full spectral module categories

For a faithfully flat map A→B of U-sized connective commutative ring spectra, let B^n=B⊗_A⋯⊗_A B with n+1 factors. Extension of scalars gives an equivalence $Mod_A≃lim_[n]∈Δ Mod_{B^n}$ in the ambient category of full infinity-categories. The transition functors are derived extension of scalars. This equivalence includes all module maps and their higher coherence, and is compatible with relative tensor products.

## Proof sketch

Tensoring with B is conservative and t-exact, and the cofiber of A→B is flat. For a B-split cosimplicial A-module, its homotopy-group cochain rows become split exact after the faithfully flat ordinary base change; faithful exactness reflects the vanishing of positive cohomology. The Postnikov-complete module t-structure then computes its totalization and shows that tensoring with B preserves it. The dual Barr–Beck criterion proves comonadicity. Its comonad is extension followed by restriction, so its coherent cobar descent data are exactly the displayed limit of full module categories. Relative tensor is computed compatibly at every stage.

## Depends on

- [Faithful flatness of connective commutative ring spectra](faithfully-flat-spectral-algebra.md)
- [Module spectra over a ring spectrum](../../../../Topology/algebraic-topology/stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)

## Proof depends on

- [Barr–Beck–Lurie monadicity](../../../../CategoryTheory/higher-categories/infinity-category-theory/adjunctions-and-monadicity/barr-beck-lurie-monadicity.md)
- [Exactness of stable mapping spectra](../../../../CategoryTheory/higher-categories/stable-infinity-categories/mapping-spectrum-exactness.md)

## Sources

- Akhil Mathew, The Galois group of a stable homotopy theory, Advances in Mathematics 291 (2016), 403–541, DOI 10.1016/j.aim.2015.12.017 — [source edition](https://arxiv.org/pdf/1404.2156v2), Theorem 3.1: explicitly states comonadicity and the full module-category totalization.
- Jacob Lurie, Derived Algebraic Geometry VII: Spectral Schemes, author manuscript (2011) — [source edition](https://www.math.ias.edu/~lurie/papers/DAG-VII.pdf), §6, Theorem 6.1; Lemmas 6.22/6.24 and Proposition 6.25 with its full homotopy-row argument.
