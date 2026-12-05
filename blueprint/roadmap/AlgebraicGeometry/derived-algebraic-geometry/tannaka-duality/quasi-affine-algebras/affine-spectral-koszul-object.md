# The affine spectral Koszul object of a finite list

Let $R$ be a connective commutative ring spectrum and $f_1,\ldots,f_r\in\pi_0R$. For each $i$ choose the multiplication map $f_i:R\to R$ representing that element. The finite Koszul $R$-module on this list is
$$K_R(f_1,\ldots,f_r)=\bigotimes_{i=1}^r\operatorname{cofib}(f_i:R\to R),$$
with tensor products over $R$ and with empty tensor $R$. Equivalently, start with $R$ and take the cofiber of multiplication by $f_i$ on the module obtained at the preceding step. The construction is indexed by the chosen list of elements, not just their ideal.

## Depends on

- [Module spectra over a ring spectrum](../../../../Topology/algebraic-topology/stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [Derived relative tensor product](../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/tensor-products-and-bimodules/relative-tensor-product.md)
- [Exactness of stable mapping spectra](../../../../CategoryTheory/higher-categories/stable-infinity-categories/mapping-spectrum-exactness.md)

## Sources

- Tobias Barthel, Drew Heard and Gabriel Valenzuela, *Local duality for structured ring spectra*, Journal of Pure and Applied Algebra 222 (2018), 433–463, DOI 10.1016/j.jpaa.2017.04.012 — [author edition, arXiv:1608.03135v2](https://arxiv.org/pdf/1608.03135v2), §3 and Lemma 3.2, pp. 10–11 (iterated cofibers and the tensor product formula).
- Tobias Barthel, Drew Heard and Gabriel Valenzuela, *Local duality in algebra and topology*, Advances in Mathematics 335 (2018), 563–663 — [author edition, arXiv:1511.03526v2](https://arxiv.org/pdf/1511.03526v2), §3.1, Definition 3.2 and Lemma 3.3, including the finite-stage factors for commutative ring spectra.
