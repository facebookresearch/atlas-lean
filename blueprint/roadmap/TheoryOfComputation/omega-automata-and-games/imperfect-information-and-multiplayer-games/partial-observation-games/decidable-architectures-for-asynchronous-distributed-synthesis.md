# Decidable architectures for asynchronous distributed controller synthesis

Which finite communication architectures admit a decidable distributed controller synthesis problem for Zielonka's asynchronous automata with causal memory?

In the asynchronous distributed control model of [distributed games with causal memory](../../reactive-synthesis/distributed-control-with-causal-memory-is-undec.md), a finite set $\mathbb{P}$ of processes communicates by rendez-vous synchronization over a fixed communication architecture specifying which processes share each action channel, and each process chooses controllable actions based on its causal view of the execution history. For synchronous shared-variable architectures (Pnueli and Rosner), the decidable architectures for general specifications are characterized by the absence of information forks (Finkbeiner and Schewe). For asynchronous Zielonka automata with causal memory, the general problem is undecidable already for six processes, whereas several architectures that are undecidable in the synchronous model remain decidable asynchronously, and no complete characterization of the decidable asynchronous architectures is known.

## Depends on

- [Distributed control of asynchronous automata with causal memory is undecidable](../../reactive-synthesis/distributed-control-with-causal-memory-is-undec.md)

## Proof depends on

None.

## Expansion

This node records an open classification question. A good expansion adds separate settled pages for: Mazurkiewicz traces and Zielonka's theorem on distributing regular trace languages; the Pnueli–Rosner undecidability theorem and the Finkbeiner–Schewe information-fork characterization for synchronous architectures; decidability of asynchronous controller synthesis for tree architectures, tree-like architectures (triangulated dependence graphs), and uniformly well-connected architectures; parameterized synthesis under bounded missing knowledge; and the equivalence with bounded-token Petri games. This page stays a question until a settling source characterizes the decidable architectures.

## What would settle it

A structural (and effectively checkable) characterization of the communication architectures $\mathcal{A}$ for which the asynchronous distributed controller synthesis problem with causal memory is decidable, proved both sufficient (by a decision procedure on every architecture in the class) and necessary (by an undecidability reduction on every architecture outside the class). Extending decidability to one additional architecture family, or proving undecidability for a single fixed architecture, narrows the boundary without completing the characterization.

## Status

The cited sources establish both positive and negative boundaries without a complete characterization; this page does not certify its present status. Gimbert (LMCS 2022) proved that general distributed control of asynchronous automata with causal memory is undecidable already for six processes (while decidable for four). On the positive side, decidability is known for tree architectures, for uniformly well-connected architectures, for parameterized controllers ensuring frequent communication (Muscholl and Schewe, MFCS 2013), and for tree-like architectures (Lehaut, Muscholl, and Piterman, 2026).

## Sources

- M. Lehaut, A. Muscholl and N. Piterman, "From Trees to Tree-Like: Distribution and Synthesis for Asynchronous Automata", *LNCS* (2025/2026), doi:10.1007/978-3-032-22730-0_19, author version arXiv:2601.14078v1, <https://arxiv.org/abs/2601.14078>: Abstract and Section 1 (Zielonka automata, contrast between synchronous Pnueli–Rosner / Finkbeiner–Schewe architectures and asynchronous decidability for trees, tree-like, and uniformly well-connected architectures alongside Gimbert's undecidability).
- A. Muscholl and S. Schewe, "Unlimited Decidability of Distributed Synthesis with Limited Missing Knowledge?", *MFCS 2013*, author copy <https://www.labri.fr/~anca/Publications/ms13mfcs.pdf>: Abstract (controller synthesis for Zielonka automata and parameterized frequent-communication controllers).
- H. Gimbert, "Distributed Asynchronous Games With Causal Memory are Undecidable", *Logical Methods in Computer Science* 18(3), 2022, article 30, doi:10.46298/lmcs-18(3:30)2022, arXiv:2110.14768v6: Introduction (undecidability for six processes, decidability for four processes).
