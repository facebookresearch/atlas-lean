# Filtered colimits of simplicial Omega-spectra

Let $(X_j)_{j\in J}$ be a diagram of level-fibrant simplicial symmetric $\Omega$-spectra indexed by a $\mathcal U$-small ordinary filtered category. Its ordinary colimit $X$ is again a level-fibrant $\Omega$-spectrum, and $X_0$ is the ordinary filtered colimit of the level-zero Kan complexes $(X_j)_0$.

## Proof sketch

The sphere-module description computes the ordinary colimit degreewise: smashing by the circle commutes with colimits, so the levelwise colimit carries the induced structure maps. At each level the colimit of Kan complexes is Kan, by the finite-horn lifting argument. The degreewise finite simplicial tests for $\operatorname{Map}_*(S^1,-)$ identify the adjoint structure map $X_n\to\operatorname{Map}_*(S^1,X_{n+1})$ with the filtered colimit of the adjoint structure maps of the $X_j$. These are weak equivalences between Kan complexes; such weak equivalences are closed under small filtered colimits. This proves the $\Omega$ condition in the stable symmetric-spectrum model.

## Depends on

- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)

## Proof depends on

- [Filtered Kan colimits and loops](filtered-kan-colimit-and-loop-comparison.md)
- [Finite pointed simplicial sets are finitely presentable](finite-pointed-simplicial-presentability.md)

## Expansion

Verify both level Kan fibrancy and the adjoint bonding equivalences.

## Sources

- M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000), 149–208, [published edition](https://doi.org/10.1090/S0894-0347-99-00320-3), Proposition 2.2.1 (sphere-module structure), Corollary 3.4.13 ($\Omega$-spectrum criterion), and the discussion before Lemma 4.2.14, p. 189 (filtered homotopy-group tests).
- D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge University Press (2019), [corrected author edition, 30 July 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Lemma 3.1.24, p. 85, and the opening of the proof of Corollary 3.9.8, pp. 134–135: arbitrary filtered colimits preserve Kan fibrancy, the finite-source pointed function-complex tests, and weak equivalences between Kan complexes.
