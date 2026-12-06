# Completed algebraic power operations on flat modules

Fix commutative Morava \(E\)-theory of positive finite height over a perfect field of
characteristic \(p\), and write \(\mathfrak m\) for the maximal ideal of \(E_0\). For a
flat \(E\)-module \(M\), both canonical maps are isomorphisms:

$$
[\mathbb T(\pi_*M)]^{\wedge}_{\mathfrak m}
\;\xleftarrow{\;\sim\;}\;L_0\mathbb T(\pi_*M)
\;\xrightarrow{\widehat\alpha\;\sim\;}\;\pi_*LP(M).
$$

Here \(P\) is the unital free commutative \(E\)-algebra functor, \(L\) is module
\(K(n)\)-localization, and \(\widehat\alpha\) is the factorization of the natural
approximation map through \(L_0\)-completion.

## Proof sketch

Write \(M\simeq\operatorname{hocolim}_{j\in J}M_j\) as a homotopy-filtered colimit of
finite-free modules. Form \(N=\bigvee_{m\ge0}\operatorname{hocolim}_{j\in J}LP_m(M_j)\).
Each localized weight at each stage is finite free, hence the wedge of the filtered
colimits has flat homotopy. The weightwise comparison on finite-free modules and
preservation of filtered colimits identify \(\pi_*N\) with \(\mathbb T(\pi_*M)\).
The homotopy colimit formula for extended powers and the universal property of
localization identify \(LN\) with \(LP(M)\); under these identifications the map
\(\pi_*N\to\pi_*LN\) is \(\alpha\). The flat-module completion edge map therefore
identifies its factorization \(\widehat\alpha\) with an isomorphism. Since
\(\mathbb T(\pi_*M)\) is flat, its zeroth derived completion is its ordinary completion.

## Depends on

- [The completed approximation functor](algebraic-approximation/completed-algebraic-approximation.md)
- [Flat Morava E-modules](e-modules-and-completion/flat-morava-e-module.md)
- [The unital free commutative E-algebra functor](localized-extended-powers/unital-free-e-algebra-power-functor.md)

## Proof depends on

- [Flat E-modules are filtered finite-free homotopy colimits](module-completion-and-freeness/flat-e-module-filtered-finite-free-presentation.md)
- [Localized extended powers preserve finite-free modules](localized-extended-powers/localized-extended-powers-finite-free.md)
- [The natural map from algebraic to spectral weight-m powers](algebraic-approximation/weight-approximation-natural-map.md)
- [The weight approximation preserves filtered colimits and reflexive coequalizers](algebraic-approximation/weight-approximation-sifted-colimits.md)
- [Algebraic approximation preserves flat modules](algebraic-approximation/algebraic-approximation-preserves-flatness.md)
- [Derived completion of flat and finitely generated modules](module-completion-and-freeness/derived-completion-flat-and-finite.md)
- [The completion edge map on flat module homotopy](module-completion-and-freeness/flat-module-completion-edge-isomorphism.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §4.7 and Proposition 4.9, pp. 346–347; arXiv v2 §4.16 and Proposition 4.17.
