# The Pełczyński basis characterization of BAP

A separable real or complex Banach space has BAP if and only if it is isomorphic to a complemented subspace of a Banach space over the same field with a Schauder basis. Here a complemented subspace is the range of a bounded linear projection.

## Proof sketch

The forward direction follows from the sharp theorem. In the reverse direction, bounded basis projections give BAP of the basis space. Write $i:E\to F$ and $p:F\to E$ for the embedding and the bounded left inverse. If $S$ is a finite-rank approximant on $F$, then $pSi$ is finite rank, $\|pSi\|\le\|p\|\,\|S\|\,\|i\|$, and its error on a compact set is controlled by the error on its compact image under $i$. This gives a finite approximation bound on $E$.

## Depends on

- [The bounded approximation property](../../bounded-approximation-property.md)
- [The continuous-coordinate Schauder model](../../../schauder-bases/schauder-coordinate-model.md)
- [Banach-space isomorphisms](../../../metric-and-nonlinear-geometry/banach-mazur/banach-space-isomorphism.md)

## Proof depends on

- [Sharp quantitative basis complementation](sharp-bap-basis-complementation.md)
- [A Schauder basis gives BAP](../../schauder-basis-implies-bap.md)

## Sources

- A. Pełczyński, [Any separable Banach space with the bounded approximation property is a complemented subspace of a Banach space with a basis](https://doi.org/10.4064/sm-40-3-239-243), *Studia Mathematica* 40 (1971), 239–243, Theorem 1, pp. 239–241.
- J. Mujica and D. M. Vieira, [Schauder bases and the bounded approximation property in separable Banach spaces](https://doi.org/10.4064/sm196-1-1), *Studia Mathematica* 196(1) (2010), 1–12, Introduction, p. 1, for the forward direction.
- J. M. Kim and B. Zheng, [History, Developments and Open Problems on Approximation Properties](https://doi.org/10.3390/math8071117), *Mathematics* 8 (2020), 1117, §1, Theorem 2, p. 2.
- J. Bonet, [The Bounded Approximation Property in Fréchet Spaces](https://jbonet.webs.upv.es/wp-content/uploads/2012/12/SeminarBAP2012_revised1.pdf), Proposition 1.16(1), p. 4; apply the projection–approximation–inclusion calculation to the Banach norm.
