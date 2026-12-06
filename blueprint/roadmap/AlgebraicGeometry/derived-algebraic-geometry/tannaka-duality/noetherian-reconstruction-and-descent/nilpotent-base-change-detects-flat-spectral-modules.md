# Flat connective modules are detected by nilpotent base change

For a nilpotent thickening R→B of connective commutative ring spectra and a connective
R-module M, M is flat if and only if B⊗_R M is flat over B.

## Proof sketch

Reduce first to R→pi_0(R), where the discrete-module tensor test is immediate. For a
nilpotent extension of discrete rings, filter each discrete test module by powers of the
kernel. Its subquotients come from B-modules, so the base-change flatness test implies
flatness on every filtration step.

## Depends on

- [Module spectra over a ring spectrum](../../../../Topology/algebraic-topology/stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [Derived relative tensor product](../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/tensor-products-and-bimodules/relative-tensor-product.md)
- [Connective quasi-coherent complex in spectral geometry](../spectral-modules-and-quasi-coherent-sheaves/connective-spectral-quasi-coherent-complex.md)

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics (2017), DOI 10.1016/j.aim.2016.08.040; author arXiv 1507.01925v1 — [checked edition](https://arxiv.org/pdf/1507.01925v1), Lemma 3.7 and complete proof.
