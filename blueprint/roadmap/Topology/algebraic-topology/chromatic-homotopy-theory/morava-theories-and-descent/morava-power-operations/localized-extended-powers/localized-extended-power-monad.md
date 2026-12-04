# Localized extended powers and their monad

The functors $P_m$ preserve $K(n)$-homology equivalences, so $LP_m(M)\xrightarrow{\sim}LP_m(LM)$. The functor $LP$ has the unique induced monad structure for which $j:P\to LP$ is a monad map.

## Proof sketch

A homology equivalence remains one after a finite tensor power, because the cofiber is homology-acyclic and tensoring preserves that property. Homotopy orbits preserve the equivalence through their simplicial colimit. The localization identity $LP\simeq LPL$ then transports unit and substitution, and the monad equations follow from those of $P$.

## Depends on

- [Completed extended powers of Morava E-modules](../e-modules-and-completion/completed-e-extended-power.md)
- [K-local completion of a Morava E-module](../e-modules-and-completion/morava-e-module-completion.md)
- [Underlying spectra of module localization](../module-completion-and-freeness/morava-module-localization-underlying-spectrum.md)
- [The unital free E-algebra power functor](unital-free-e-algebra-power-functor.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 3.8, p. 337 (arXiv v2 Proposition3.16)..
