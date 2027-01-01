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

- [A low-energy bound for the half-trace](a-low-energy-bound-for-the-half-trace.md), to start above the periodic level.
- [Alternating signs of the half-trace at Dirichlet levels](half-trace-at-the-dirichlet-levels.md), to reach both levels arbitrarily far to the right.
- [Entire dependence of the principal matrix on the spectral parameter](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/entire-principal-matrix.md), for continuity and Taylor expansion of the half-trace.
- [Sign of the slope on a real band](../../../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stationary-floquet-band-edges/sign-of-the-slope-on-a-real-band.md), to exclude a stationary point strictly between the levels.
- [Stationary edge test for the monodromy](../../../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stationary-floquet-band-edges/stationary-edge-test-for-the-monodromy.md), to identify the double eigenvalues.
- [Curvature at a stationary Floquet edge](../../../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stationary-floquet-band-edges/curvature-at-a-stationary-floquet-edge.md), to distinguish a contact inside the band set from an isolated band point.
- Rolle's theorem for a differentiable real function on an interval.
- [The one-period spectra are discrete and selected by the two half-trace levels](periodic-and-antiperiodic-spectra-by-the-half-trace.md): the two horizontal levels +1 and −1 label the boundary problems; eigenvalues of multiplicity two are recorded twice.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the half-trace starts above +1 below the spectrum. Between the two levels it cannot reverse direction, and at a stationary edge it turns back into the band. Crossing versus touching accounts for strict separation of bands’ endpoints versus a repeated gap endpoint.

## Expansion

Check the edge enumeration against Theorem 5.33 and the local tests against Lemma 5.29,
Corollary 5.31 and Lemma 5.32. In particular, count a stationary edge twice even though
it is not a boundary point of the union of the closed bands.

## Related topics

- [One-dimensional Bloch–Floquet theorem and band criterion](../../../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/bloch-floquet-theorem-one-dimensional.md): the Bloch criterion for the periodic Schrödinger equation separates bands and gaps by the full trace; it does not index both coupled spectra for this weighted problem.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=188), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.6, Theorem 5.33, pp. 179–180, (5.127)–(5.130), and Figure 5.2, p. 180.
