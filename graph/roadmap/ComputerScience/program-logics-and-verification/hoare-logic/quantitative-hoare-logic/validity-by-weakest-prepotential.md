# Quantitative validity as a bound on the weakest prepotential

For every integer-state IMP command $c$ and potentials $P,Q$ from states to $\mathbb N\cup\{\infty\}$, validity of the quantitative triple is equivalent to a pointwise upper bound on the weakest prepotential $\mathrm{wp}(c,Q)$:

$$
\models_2\{P\}\,c\,\{Q\}
\quad\Longleftrightarrow\quad
\forall s,\quad \mathrm{wp}(c,Q)(s)\le P(s),
$$

where $s$ ranges over all states, including those with $P(s)=\infty$.

## Depends on

- [Timed big-step semantics of IMP with integer states](big-step-semantics-of-imp-with-execution-time.md)
- [Potentials over integer states](potential.md)
- [Quantitative Hoare logic](quantitative-hoare-logic.md)
- [Weakest prepotential of a timed IMP command](weakest-prepotential.md)

## Proof depends on

- [Determinism of timed IMP execution](timed-execution-determinism.md)

## Sources

- M. P. L. Haslbeck, *Verified Quantitative Analysis of Imperative Algorithms*, doctoral dissertation, Technische Universität München, 2021, <https://mediatum.ub.tum.de/doc/1596032/1596032.pdf>, Section 2.3, p. 17, Lemma 8.
- M. P. L. Haslbeck and T. Nipkow, "Hoare Logics for Time Bounds", *Archive of Formal Proofs*, 2018, [release of February 6, 2026](https://isa-afp.org/release/afp-Hoare_Time-2026-02-06.tar.gz), `Quant_Hoare`, Section 5.4 (`wp2_is_weakestprePotential` after `wp2_is_weakestprePotential1` and `wp2_is_weakestprePotential2`).
