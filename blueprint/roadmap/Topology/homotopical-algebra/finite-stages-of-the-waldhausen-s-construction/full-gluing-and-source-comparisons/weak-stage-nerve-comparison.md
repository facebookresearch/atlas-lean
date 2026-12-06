# Chosen-zero and zero-object diagonal S-stage nerves are levelwise equivalent

For a small full Waldhausen category $\mathcal C$ with a chosen zero object, the strict-stage
inclusions give a map of bisimplicial sets

$$NwS_\bullet^{\mathrm{str}}(\mathcal C)\longrightarrow NwS_\bullet^z(\mathcal C).$$

At every fixed stage degree $n$ this is a simplicial homotopy equivalence of
nerves. The bisimplicial map preserves the distinguished zero vertex.

## Proof sketch

The inclusions commute with stage restriction, and therefore induce the
bisimplicial map by applying the nerve. At degree $n$, take a quasi-inverse
of the weak-category inclusion. The unit and counit are natural
isomorphisms in the weak stage categories. Each isomorphism gives a functor
out of the corresponding category times $[1]$. Nerve preserves products
and $N[1]=\Delta[1]$, giving simplicial homotopies between the composites and
the identities. The inclusion fixes the constant-zero diagram.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [The full Waldhausen gluing axiom](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)
- [Nerve of a category](../../../simplicial-homotopy-theory/nerve-of-category.md)
- [Geometric realization of a bisimplicial set](bisimplicial-realization.md)
- [The bisimplicial nerve of weak equivalences of S-stages](weak-stage-bisimplicial-nerve.md)

## Proof depends on

- [Chosen-zero and zero-object diagonal weak stage categories are equivalent](strict-stage-weak-category-equivalence.md)
- [Strict-stage inclusions commute with restriction](strict-inclusion-simplicial-compatibility.md)
- [Natural transformations give nerve homotopies](../../../simplicial-homotopy-theory/nerve-homotopies/nerve-homotopy.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [§1.3, p. 329, weak stage categories; Proposition 1.3.1, p. 330, homotopy from a natural transformation](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [IV Definition 3.1.4, §3.2 and Example 3.2.1, nerve, natural transformations and equivalences](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
