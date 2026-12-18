# Validity of sequential composition in quantitative Hoare logic

Let $c_1,c_2$ be commands of integer-state IMP and $P,R,Q$ potentials, that is, functions from states to $\mathbb N\cup\{\infty\}$. Write $\models_2$ for quantitative validity and $c_1;c_2$ for execution of $c_1$ followed by $c_2$. Then

$$
\bigl(\models_2\{P\}\,c_1\,\{R\}\bigr)\quad\land\quad
\bigl(\models_2\{R\}\,c_2\,\{Q\}\bigr)
\quad\Longrightarrow\quad
\models_2\{P\}\,c_1;c_2\,\{Q\}.
$$

## Depends on

- [Timed big-step semantics of IMP with integer states](big-step-semantics-of-imp-with-execution-time.md)
- [Potentials over integer states](potential.md)
- [Quantitative Hoare logic](quantitative-hoare-logic.md)

## Proof depends on

None.

## Sources

- M. P. L. Haslbeck, *Verified Quantitative Analysis of Imperative Algorithms*, doctoral dissertation, Technische Universität München, 2021, <https://mediatum.ub.tum.de/doc/1596032/1596032.pdf>, Section 2.3, p. 15, Lemma 6.
- M. P. L. Haslbeck and T. Nipkow, "Hoare Logics for Time Bounds", *Archive of Formal Proofs*, 2018, [release of February 6, 2026](https://isa-afp.org/release/afp-Hoare_Time-2026-02-06.tar.gz), `Quant_Hoare`, Sections 5.1 and 5.3 (`hoare2_valid`, `Seq_sound`).
