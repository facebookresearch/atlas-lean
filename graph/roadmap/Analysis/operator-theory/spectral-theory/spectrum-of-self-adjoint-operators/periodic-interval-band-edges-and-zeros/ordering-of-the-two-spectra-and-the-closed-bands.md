# Alternating pairs of periodic and antiperiodic edges order the closed bands

For the regular periodic equation, write $\Sigma=\{E\in\mathbb R:|\Delta(E)|\le1\}$ using the half-trace of the period matrix. Its edges, indexed with repeated values at a collapsed gap, admit an ordering $E_0<E_1\le E_2<E_3\le E_4<\cdots$ with $E_k\to+\infty$, and

$$\Sigma=\bigcup_{j\ge0}[E_{2j},E_{2j+1}].$$

The periodic spectrum consists of $E_0$ and the pairs $(E_{4j-1},E_{4j})$ for $j\ge1$. The antiperiodic spectrum consists of the pairs $(E_{4j-3},E_{4j-2})$ for $j\ge1$. Consecutive bands can touch at $E_{2j-1}=E_{2j}$; no gap is required to be open.

## Depends on

- [The one-period spectra are discrete and selected by the two half-trace levels](periodic-and-antiperiodic-spectra-by-the-half-trace.md)
- [Coupled and equal-angle separated conditions over one period](endpoint-conditions-over-one-coefficient-period.md)
- [Characteristic roots of a planar linear system](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-char-root.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [The one-period spectra are discrete and selected by the two half-trace levels](periodic-and-antiperiodic-spectra-by-the-half-trace.md): the two horizontal levels +1 and −1 label the boundary problems; eigenvalues of multiplicity two are recorded twice.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the half-trace starts above +1 below the spectrum. Between the two levels it cannot reverse direction, and at a stationary edge it turns back into the band. Crossing versus touching accounts for strict separation of bands’ endpoints versus a repeated gap endpoint.

## Expansion

Attach the low-energy bound and the derivative and curvature tests of Lemma 5.29, Corollary 5.31 and Lemma 5.32 that determine how the half-trace traverses its edge levels.

## Related topics

- [One-dimensional Bloch–Floquet theorem and band criterion](../../../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/bloch-floquet-theorem-one-dimensional.md): the Bloch criterion for the periodic Schrödinger equation separates bands and gaps by the full trace; it does not index both coupled spectra for this weighted problem.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=188), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.6, Theorem 5.33, pp. 179–180, (5.127)–(5.130), and Figure 5.2, p. 180.
