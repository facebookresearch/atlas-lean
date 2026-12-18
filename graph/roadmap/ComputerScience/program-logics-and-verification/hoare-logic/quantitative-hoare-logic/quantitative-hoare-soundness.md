# Soundness of quantitative Hoare logic

Let $c$ be an integer-state IMP command and $P,Q$ arbitrary functions from states to $\mathbb N\cup\{\infty\}$. Write $\vdash_2$ for derivability by the six quantitative Hoare rules and $\models_2$ for quantitative validity. Every derivable triple is valid:

$$
\vdash_2\{P\}\,c\,\{Q\}
\quad\Longrightarrow\quad
\models_2\{P\}\,c\,\{Q\}.
$$

## Depends on

- [Timed big-step semantics of IMP with integer states](big-step-semantics-of-imp-with-execution-time.md)
- [Potentials over integer states](potential.md)
- [Quantitative Hoare logic](quantitative-hoare-logic.md)

## Proof depends on

- [Validity of sequential composition in quantitative Hoare logic](validity-of-sequential-composition.md)

## Sources

- M. P. L. Haslbeck and T. Nipkow, "Hoare logics for time bounds: a study in meta theory", *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2018)*, LNCS 10805, Springer, 2018, pp. 155–171, <https://doi.org/10.1007/978-3-319-89960-2_9>, Section 3.2, p. 162, Fig. 3 and Theorem 5.
- M. P. L. Haslbeck, *Verified Quantitative Analysis of Imperative Algorithms*, doctoral dissertation, Technische Universität München, 2021, <https://mediatum.ub.tum.de/doc/1596032/1596032.pdf>, Section 2.3, pp. 15–17, Fig. 2.3 and Theorem 7.
- M. P. L. Haslbeck and T. Nipkow, "Hoare Logics for Time Bounds", *Archive of Formal Proofs*, 2018, [release of February 6, 2026](https://isa-afp.org/release/afp-Hoare_Time-2026-02-06.tar.gz), `Quant_Hoare`, Sections 5.1–5.3 (`hoare2_valid`, `hoare2`, `hoare2_sound`).
