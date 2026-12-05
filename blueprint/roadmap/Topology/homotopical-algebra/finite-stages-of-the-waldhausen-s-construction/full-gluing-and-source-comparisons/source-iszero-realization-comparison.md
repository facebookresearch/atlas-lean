# Chosen-zero and zero-object diagonal S-realizations agree

Let $\mathcal C$ be a small full Waldhausen category with a chosen zero object. The strict-stage
inclusion induces a basepoint-preserving weak homotopy equivalence

$$B(NwS_\bullet^{\mathrm{str}}(\mathcal C))\longrightarrow B(NwS_\bullet^z(\mathcal C)).$$

The basepoint is the vertex of the constant-zero stage. For any finite
positive number of iterated S-directions, the comparison obtained by including
the chosen-zero category into the zero-object diagonal category in each
direction likewise induces a basepoint-preserving weak homotopy equivalence
on total realizations of the multisimplicial weak-stage nerves.

## Proof sketch

For one direction, the inclusion yields a bisimplicial map and the nerve of
its weak stage inclusion in every row is a simplicial homotopy equivalence.
The rowwise realization theorem gives a homotopy equivalence of the double
realizations.

For iteration, the normalization quasi-inverse fixes the constant-zero
diagram. It preserves cofibrations by invariance of the relative maps and
preserves objectwise weak equivalences by conjugation. It preserves
cofibration pushouts because an equivalence preserves colimits that exist:
transport the cocone bijections by full faithfulness and essential
surjectivity. The inclusion and this exact quasi-inverse therefore give an
exact equivalence at each fixed degree. Applying another S-stage to such an
equivalence preserves it: postcompose both functors, and apply the unit and
counit objectwise; the component isomorphisms are also weak equivalences.
At a fixed tuple of degrees, replace the diagonal conventions from the
innermost stage outwards. This gives a category equivalence on the weak
stage categories, hence a homotopy equivalence on their realized nerves.
The forward inclusions commute with simplex operators, so they define the
multisimplicial comparison. Take the diagonal in the S-directions. The
natural comparison of double and diagonal realization, applied repeatedly,
identifies total realization with double realization of this bisimplicial set.
Each row now comes from a fixed tuple of equal S-degrees, so the rowwise
realization theorem applies. Every forward inclusion fixes the zero stage.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [The full Waldhausen gluing axiom](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)
- [Nerve of a category](../../../simplicial-homotopy-theory/nerve-of-category.md)
- [Geometric realization of a bisimplicial set](bisimplicial-realization.md)
- [The bisimplicial nerve of weak equivalences of S-stages](weak-stage-bisimplicial-nerve.md)
- [Weak homotopy equivalences of spaces](../../../algebraic-topology/homotopy-theory/based-spaces-and-maps/homotopy-products-and-retracts/weak-homotopy-equivalence.md)

## Proof depends on

- [Chosen-zero and zero-object diagonal S-stage nerves are levelwise equivalent](weak-stage-nerve-comparison.md)
- [Rowwise homotopy equivalences induce a bisimplicial realization equivalence](bisimplicial-rowwise-realization-equivalence.md)
- [Chosen-zero and zero-object diagonal stage categories are equivalent](strict-stage-inclusion-equivalence.md)
- [Strict normalization respects relative cofibrations](normalization-cofibration-compatibility.md)
- [Strict-stage inclusions commute with restriction](strict-inclusion-simplicial-compatibility.md)
- [The S-construction is simplicial in full Waldhausen categories](simplicial-full-waldhausen-refinement.md)
- [Iterated S-stages inherit full gluing](iterated-s-stage-gluing.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [§1.3, pp. 328–330, exact stages, weak-stage nerves and iteration](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [IV §3.2 and Example 3.2.1, realized nerves of equivalences; IV Definition 3.6 and Theorem 3.6.1(i), diagonal and rowwise comparisons; IV Remark 8.5.5, iterated realization](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
- T. Leinster, *Basic Category Theory*, Cambridge University Press (2014) — [§§1.3 and 5.2, equivalences and colimit universal properties](https://doi.org/10.1017/CBO9781107360068).
