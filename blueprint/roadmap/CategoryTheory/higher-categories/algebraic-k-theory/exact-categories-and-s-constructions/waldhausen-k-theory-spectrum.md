# The Waldhausen K-theory spectrum

For a small Waldhausen category $\mathcal W$ satisfying the gluing axiom, iterated
S-construction and realization of weak equivalences form a connective spectrum
$K(\mathcal W)$, with $\Omega^\infty K(\mathcal W)\simeq\Omega|wS_\bullet\mathcal W|$
and $K_n(\mathcal W)=\pi_nK(\mathcal W)$ for $n\ge0$.

## Construction

The one-skeleton maps and simplicial path construction give the successive deloopings.
The construction requires the full Waldhausen gluing axiom and the compatible iterated S-constructions.

## Depends on

- [Waldhausen categories without the gluing axiom](../../../../Topology/homotopical-algebra/waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../../../../Topology/homotopical-algebra/finite-stages-of-the-waldhausen-s-construction/is-stage.md)
- [The category of spectra](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra.md)

## Sources

- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), IV Definition 8.5, Lemma 8.5.4 and Remark 8.5.5.

## Expansion

This construction still requires the following prerequisites.

1. A full Waldhausen category: complete the pointed cofibration and weak-equivalence data by the gluing axiom. A map between two cofibration spans which is a weak equivalence at all three objects must induce a weak equivalence on their pushouts.
2. The categories $S_n\mathcal W$, with cofibrations and objectwise weak equivalences, their gluing property, and the compatible face and degeneracy functors. A predicate identifying individual finite stages does not supply this simplicial Waldhausen-category construction.
3. Iterated S-constructions, realizations of their weak-equivalence subcategories and the spectrum structure maps.
4. An independent S-construction additivity theorem and its delooping consequence, proving the positive Omega-spectrum property and the stated infinite-loop-space identification. The spectrum-level additivity theorem uses $K(\mathcal W)$ and cannot serve as the earlier construction prerequisite.

Until these supports are present, the category without gluing and its finite-stage predicate do not establish the K-spectrum construction.
