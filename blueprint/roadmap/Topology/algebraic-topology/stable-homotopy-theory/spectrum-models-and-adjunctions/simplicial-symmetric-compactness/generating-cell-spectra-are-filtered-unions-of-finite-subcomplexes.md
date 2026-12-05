# Cell spectra are filtered unions of finite subcomplexes

Every I-cell simplicial symmetric spectrum C is the ordinary filtered colimit of its finite subcomplexes, ordered by inclusion. A map from any finitely presentable ordinary spectrum into C factors through a finite subcomplex. The same finite-stage argument identifies equality of two such representatives.

## Proof sketch

Induct on the cell ordinal. At a successor stage, each new cell's
attaching map factors through a finite subcomplex of the preceding
stage by finite presentability of the free boundary. A finite set of
new cells can be attached over the finite union of those supports and
any previously specified finite subcomplex. Unions of finite lists of
cell labels which are already closed under their attaching maps are
still closed. The maps from the resulting finite subcomplexes are
level inclusions: in each simplicial degree the pushout adds the
complement of the boundary in the free cell, without identifying old
elements. This also shows that the union includes the whole next stage.
At a limit stage each finite set of labels occurs below one earlier
stage, so the induction continues. The resulting filtered ordinary
colimit is the whole cellular object; the factorization and equality
of finite-stage representatives follow by applying finite presentability.

## Depends on

- [Generating cells in the simplicial symmetric stable model](simplicial-symmetric-generating-cells.md)

## Proof depends on

- [Free finite simplicial spectra are finitely presentable](free-finite-simplicial-spectra-are-finitely-presentable.md)

## Expansion

Construct the finite-support diagram and prove its union property.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Proposition 2.2.7, Proposition 3.3.3 and Lemma 3.2.11; finite-support induction derived explicitly.
- Elmendorf, Kriz, Mandell and May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS (1997) — [published source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), III Lemma 2.3 finite-subcomplex factorization, used as a cellular proof companion rather than a change of model.
