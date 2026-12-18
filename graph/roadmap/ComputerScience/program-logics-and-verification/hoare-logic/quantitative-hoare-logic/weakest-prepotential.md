# Weakest prepotential of a timed IMP command

Let $c$ be an integer-state IMP command and $Q$ a postpotential, a function from states to $\mathbb N\cup\{\infty\}$. For a state $s$, write $(c,s)\Rightarrow_p t$ when $c$ terminates from $s$ in state $t$ after $p\in\mathbb N$ time units. Using the unique time and final state when such a run exists, define the **weakest prepotential** by

$$
\mathrm{wp}(c,Q)(s)=
\begin{cases}
p+Q(t) & \text{if } (c,s)\Rightarrow_p t,\\
\infty & \text{if there is no terminating run from } s.
\end{cases}
$$

Addition is in the extended naturals, so $p+\infty=\infty$.

## Depends on

- [Timed big-step semantics of IMP with integer states](big-step-semantics-of-imp-with-execution-time.md)
- [Potentials over integer states](potential.md)
- [Determinism of timed IMP execution](timed-execution-determinism.md)

## Proof depends on

None.

## Sources

- M. P. L. Haslbeck and T. Nipkow, "Hoare logics for time bounds: a study in meta theory", *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2018)*, LNCS 10805, Springer, 2018, pp. 155–171, <https://doi.org/10.1007/978-3-319-89960-2_9>, Section 2, p. 156, and Section 3.2, p. 162, definition after Theorem 5.
- M. P. L. Haslbeck, *Verified Quantitative Analysis of Imperative Algorithms*, doctoral dissertation, Technische Universität München, 2021, <https://mediatum.ub.tum.de/doc/1596032/1596032.pdf>, Section 2.3, p. 17, definition before Lemma 8.
- M. P. L. Haslbeck and T. Nipkow, "Hoare Logics for Time Bounds", *Archive of Formal Proofs*, 2018, [release of February 6, 2026](https://isa-afp.org/release/afp-Hoare_Time-2026-02-06.tar.gz), `Big_StepT`, Section 3.4 (`terminates`, `thestate`, `thetime`), and `Quant_Hoare`, Section 5.4 (`wp2_alt`).
