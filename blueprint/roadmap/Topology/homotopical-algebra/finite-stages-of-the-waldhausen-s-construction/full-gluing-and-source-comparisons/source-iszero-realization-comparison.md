# Source and IsZero S-realizations agree

Let $\mathcal C$ be a small full Waldhausen category. The strict-stage inclusion induces a basepoint-preserving weak homotopy equivalence

$$B\bigl(NwS_\bullet^{\mathrm{str}}(\mathcal C)\bigr)\longrightarrow B\bigl(NwS_\bullet^z(\mathcal C)\bigr),$$

where $B$ is double geometric realization and the basepoint is the constant-zero stage. The same assertion holds for any finite number of iterated $S$ directions, using the inclusion in every strict-versus-zero-object diagonal direction and total geometric realization of the resulting multisimplicial nerve.

## Proof sketch

The degreewise nerve comparison is a rowwise simplicial homotopy equivalence and is a map of bisimplicial sets. The rowwise realization theorem gives the displayed homotopy equivalence, hence its weak homotopy equivalence. For iterates, strict normalization and cofibration compatibility give an exact quasi-inverse to each stage inclusion: the ordinary category equivalence preserves the relevant pushouts, and conjugation preserves objectwise weak equivalences. The simplicial exact functorial refinement applies the remaining stage directions to these equivalences. At every fixed tuple of stage degrees the nerve comparison is thus a homotopy equivalence. Repeat the rowwise realization argument in each of the finitely many directions. Inclusion fixes the chosen zero in every direction, proving basepoint preservation. This compares realizations and does not assert the later additivity or positive Omega-spectrum conclusions.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Gluing](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)
- [Nerve of a category](../../../simplicial-homotopy-theory/nerve-of-category.md)
- [Geometric realization of a simplicial set](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)
- [Weak homotopy equivalences of spaces](../../../algebraic-topology/homotopy-theory/based-spaces-and-maps/homotopy-products-and-retracts/weak-homotopy-equivalence.md)

## Proof depends on

- [Strict and IsZero S-stage nerves are levelwise equivalent](weak-stage-nerve-comparison.md)
- [Rowwise homotopy equivalences induce a bisimplicial realization equivalence](bisimplicial-rowwise-realization-equivalence.md)
- [Strict-zero stages and IsZero stages have equivalent categories](strict-stage-inclusion-equivalence.md)
- [Strict normalization respects relative cofibrations](normalization-cofibration-compatibility.md)
- [Strict-stage inclusions commute with restriction](strict-inclusion-simplicial-compatibility.md)
- [The S-construction is simplicial in full Waldhausen categories](simplicial-full-waldhausen-refinement.md)
- [Iterated S-stages inherit full gluing](iterated-s-stage-gluing.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Nerve and realization conventions for iterated S, §1.3, pp. 328–330](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definition 3.6 and Theorem 3.6.1(i); IV Definitions 8.3–8.3.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
