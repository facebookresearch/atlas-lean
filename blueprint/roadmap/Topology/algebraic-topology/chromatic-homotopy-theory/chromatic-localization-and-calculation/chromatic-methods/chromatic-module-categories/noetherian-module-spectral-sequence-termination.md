# A Noetherian module spectral sequence terminates

Let a spectral sequence have compatible module page data over a fixed left Noetherian
ring R: its differentials are R-linear in the grading convention and its next-page
homology identifications use the same R-action. If E_2 is finitely generated over R,
there are no nonzero differentials after some finite page.

## Proof sketch

Express its pages as cycle and boundary subquotients of E_2. The ascending boundary
submodules stabilize by the Noetherian condition. Any later nonzero differential would
enlarge that stabilized boundary submodule, so all later differentials are zero.

## Depends on

- [Module page data of a spectral sequence](../../../../../../CategoryTheory/homological-algebra/module-spectral-sequences/module-spectral-sequence-page-data.md)
- [Finitely generated module](../../../../../../RingTheory/modules/finitely-generated-module.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../../../../RingTheory/noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)

## Sources

- M. J. Hopkins and J. H. Smith, Nilpotence and Stable Homotopy Theory II, Annals of Mathematics 148 (1998), 1–49 — [checked edition](https://doi.org/10.2307/120991), Lemma A.6 and its proof, p. 43.
