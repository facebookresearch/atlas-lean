# Tensor reconstruction over a field glues across an open and its closed complement

For a noetherian classical quasi-geometric stack X with open U and reduced closed
complement Z, if U and Z are tannakian, then every colimit-preserving symmetric monoidal
F:D_qc(X)→D(K) preserving connective and almost perfect objects, with K a field, is
geometric.

## Proof sketch

If F(O_Z)=0, supported-coherent generation makes F vanish on the local-cohomology term,
so F(O_U)=K and the functor factors through U. Otherwise pi_0(F(O_Z))=K, giving an
algebra map F(O_Z)→K; the extension/restriction composite on D(K) is the identity and F
factors through Z. Tannakian reconstruction on the appropriate stratum yields the
desired map.

## Depends on

- [Tannakian spectral prestack](tannakian-spectral-stack.md)
- [Quasi-coherent infinity-category of a spectral prestack](../spectral-modules-and-quasi-coherent-sheaves/spectral-quasi-coherent-infinity-category.md)

## Proof depends on

- [A localization that kills a quotient kills all supported spectral modules](localization-vanishing-on-supported-spectral-modules.md)

## Expansion

- The vanishing case uses generation of supported coherent objects by modules on Z and the local-cohomology triangle. Keep these precise noetherian support facts in the shared manifest.

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics (2017), DOI 10.1016/j.aim.2016.08.040; author arXiv 1507.01925v1 — [checked edition](https://arxiv.org/pdf/1507.01925v1), Proof of Theorem 5.1, pp.19–20, its two open/closed cases.
