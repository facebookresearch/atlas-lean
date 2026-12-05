# Eventually connective modules converge along ring Postnikov base changes

Let R be a connective commutative ring spectrum, R_n=τ≤nR, and M∈Mod_R with π_i(M)=0 for i<m for some integer m. Then M→lim_n(M⊗_R R_n) is an equivalence, compatible with the R-module action.

## Proof sketch

The fibre of R→R_n is (n+1)-connective. Tensoring an m-connective module with it gives a fibre whose connectivity is at least m+n+1. Thus the base-change tower agrees with M through every fixed homotopy degree from a sufficiently late stage. The complete module Postnikov tower, computed through underlying spectra, identifies the inverse limit with M. This argument needs the eventual lower bound; it does not assert convergence for arbitrary unbounded modules.

## Depends on

- [Module spectra over a ring spectrum](../../../../Topology/algebraic-topology/stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [Connective quasi-coherent complex in spectral geometry](connective-spectral-quasi-coherent-complex.md)

## Proof depends on

- [Postnikov towers of connective E_n algebras](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectral-structures-and-cohomology/spectral-algebra/structured-ring-spectra/structured-ring-postnikov-tower.md)
- [Exactness of stable mapping spectra](../../../../CategoryTheory/higher-categories/stable-infinity-categories/mapping-spectrum-exactness.md)

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Proof of Lemma 2.10, final convergence argument for any eventually connective complex; proof of Lemma 2.12, connective tensor-bound argument.
