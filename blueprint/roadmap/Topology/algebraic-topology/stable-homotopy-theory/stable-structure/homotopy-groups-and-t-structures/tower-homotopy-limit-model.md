# The fiber model of a spectrum tower limit

For a coherent tower X_0←X_1←⋯ in Sp, its infinity-categorical limit is naturally equivalent to fib(1−s:∏_nX_n→∏_nX_n), where the nth component of s is $X_{n+1}→X_n$ after projection.

## Proof sketch

In Fun(N^op,Sp), let F_n(A) be the free diagram at n: its value is A at m≤n and zero at m>n. Mapping F_n(A) to X is mapping A to X_n. The natural sequence ⊕_nF_n(A)→⊕_nF_n(A)→const(A), whose first map is 1 minus the maps $F_n(A)→F_{n+1}(A)$, is a cofiber sequence. At m its augmentation is the sum map on $⊕_{n≥m}A$; the basis e_m together with $e_n−e_{n+1}$ gives an invertible matrix with finitely supported columns, proving the claim pointwise. Exact mapping spectra into X turn this sequence into the fiber of 1−s on ∏_nMap(A,X_n). The constant-diagram/limit adjunction and Yoneda identify the displayed spectrum with the coherent limit. This supplies the infinity-categorical dictionary missing from a construction made only in the homotopy category.

## Depends on

- [The category of spectra](../../spectra.md)
- [Exactness of stable mapping spectra](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/mapping-spectrum-exactness.md)

## Proof depends on

- [Pointwise left Kan extension](../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)
- [The higher Yoneda embedding is fully faithful](../../../../../CategoryTheory/higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)

## Sources

- Douglas Ravenel, Nilpotence and Periodicity in Stable Homotopy Theory, Princeton, 1992 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Appendix A, Definition A.5.14 and the paragraph distinguishing the homotopy-category construction from a categorical limit.
- Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory, Geom. Topol. 17 (2013), 733–838 — [source edition](https://doi.org/10.2140/gt.2013.17.733), §2.3, stable mapping spectra and spectrum-object model.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §4.3.2, Kan extensions, and §5.1.2, pointwise functor-category colimits.
