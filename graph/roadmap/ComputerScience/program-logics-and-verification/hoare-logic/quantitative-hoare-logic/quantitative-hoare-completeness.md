# Completeness of quantitative Hoare logic

Let $c$ be an integer-state IMP command and $P,Q$ arbitrary functions from states to $\mathbb N\cup\{\infty\}$. Write $\vdash_2$ for derivability by the six quantitative Hoare rules and $\models_2$ for quantitative validity. Every valid triple is derivable:

$$
\models_2\{P\}\,c\,\{Q\}
\quad\Longrightarrow\quad
\vdash_2\{P\}\,c\,\{Q\}.
$$

## Depends on

- [Timed big-step semantics of IMP with integer states](big-step-semantics-of-imp-with-execution-time.md)
- [Potentials over integer states](potential.md)
- [Quantitative Hoare logic](quantitative-hoare-logic.md)

## Proof depends on

- [Determinism of timed IMP execution](timed-execution-determinism.md)
- [Weakest prepotential of a timed IMP command](weakest-prepotential.md)
- [Quantitative validity as a bound on the weakest prepotential](validity-by-weakest-prepotential.md)
- [Derivability from the weakest prepotential](derivability-from-the-weakest-prepotential.md)

## Sources

- M. P. L. Haslbeck and T. Nipkow, "Hoare logics for time bounds: a study in meta theory", *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2018)*, LNCS 10805, Springer, 2018, [Nipkow's copy](https://www21.in.tum.de/~nipkow/pubs/tacas18.pdf), Section 3.2, Fig. 3 on p. 8 and Theorem 6 on p. 9.
- M. P. L. Haslbeck and T. Nipkow, "Hoare Logics for Time Bounds", *Archive of Formal Proofs*, 2018, [release of February 6, 2026](https://isa-afp.org/release/afp-Hoare_Time-2026-02-06.tar.gz), `Quant_Hoare`, Section 5.4 (`hoare2_complete`).
