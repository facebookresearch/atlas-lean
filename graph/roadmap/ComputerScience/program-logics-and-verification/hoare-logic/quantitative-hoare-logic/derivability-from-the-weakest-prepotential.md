# Derivability from the weakest prepotential

For any integer-state IMP command $c$ and any postpotential $Q$ from states to $\mathbb N\cup\{\infty\}$, the six rules of quantitative Hoare logic derive the triple with weakest prepotential $\mathrm{wp}(c,Q)$:

$$
\vdash_2\{\mathrm{wp}(c,Q)\}\,c\,\{Q\}.
$$

## Depends on

- [Timed big-step semantics of IMP with integer states](big-step-semantics-of-imp-with-execution-time.md)
- [Potentials over integer states](potential.md)
- [Quantitative Hoare logic](quantitative-hoare-logic.md)
- [Weakest prepotential of a timed IMP command](weakest-prepotential.md)

## Proof depends on

- [Equations for the weakest prepotential](weakest-prepotential-equations.md)

## Sources

- M. P. L. Haslbeck and T. Nipkow, "Hoare logics for time bounds: a study in meta theory", *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2018)*, LNCS 10805, Springer, 2018, pp. 155–171, <https://doi.org/10.1007/978-3-319-89960-2_9>, Section 3.2, p. 163, Lemma 2.
- M. P. L. Haslbeck, *Verified Quantitative Analysis of Imperative Algorithms*, doctoral dissertation, Technische Universität München, 2021, <https://mediatum.ub.tum.de/doc/1596032/1596032.pdf>, Section 2.3, p. 17, Lemma 10.
- M. P. L. Haslbeck and T. Nipkow, "Hoare Logics for Time Bounds", *Archive of Formal Proofs*, 2018, [release of February 6, 2026](https://isa-afp.org/release/afp-Hoare_Time-2026-02-06.tar.gz), `Quant_Hoare`, Section 5.4 (`wp2_is_pre`).
