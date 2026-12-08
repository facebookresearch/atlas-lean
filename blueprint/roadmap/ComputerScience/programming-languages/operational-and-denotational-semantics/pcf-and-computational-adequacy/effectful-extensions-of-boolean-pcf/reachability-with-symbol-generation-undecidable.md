# Reachability for Boolean PCF with symbol generation is undecidable

Boolean PCF extended with a primitive that generates fresh symbols and an equality test on symbols has an undecidable reachability problem.

**Theorem.** Extend [Boolean PCF](boolean-pcf-and-its-reachability-problem.md) with a type $\mathbf{sym}$, an expression $\mathbf{gensym}()$ of type $\mathbf{sym}$ and, for $M_1, M_2 : \mathbf{sym}$, an equality test $M_1 = M_2 : \mathbf{bool}$, with reductions $E[\mathbf{gensym}()] \longrightarrow E[\ell]$ for a run-time label $\ell$ not occurring in $E$, $E[\ell = \ell] \longrightarrow E[\mathbf{true}]$ and $E[\ell_1 = \ell_2] \longrightarrow E[\mathbf{false}]$ for $\ell_1 \ne \ell_2$. The reachability problem for this language is undecidable.

## Depends on

- [Boolean PCF and its reachability problem](boolean-pcf-and-its-reachability-problem.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

The encoding of a Minsky machine represents numbers by symbols. A symbol $\ell_{\mathit{zero}}$ represents $0$, and the program threads a decrement function $d$ through all program points. Incrementing $x$ generates a fresh symbol $y$ and returns it together with the updated decrement function $\lambda z.\ \mathbf{if}\ z = y\ \mathbf{then}\ x\ \mathbf{else}\ d(z)$. A zero test compares with $\ell_{\mathit{zero}}$, and a decrement applies $d$. A number other than $0$ may be represented by several symbols, which is harmless because the machine only tests for zero. Halting becomes $\mathbf{fail}$, so the machine halts iff the program reaches $\mathbf{fail}$. A good expansion adds a page that defines the extended language with its operational semantics and a lemma stating that the encoding of a two-counter machine reaches $\mathbf{fail}$ exactly when the machine halts (Section 3.3 of the source).

## Sources

- Naoki Kobayashi, "On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus", *Proceedings of the ACM on Programming Languages* 9(POPL), 2025, pp. 1136–1166, <https://doi.org/10.1145/3704875>; read as arXiv:2411.06086v2, <https://arxiv.org/abs/2411.06086v2>: Theorem 3.2 in Section 3.3 ("Extension with Symbol Generation") with its encoding, in the numbering of that version.
