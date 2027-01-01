# Finiteness of reachability from a zero configuration of a lossy counter machine is undecidable

Whether a lossy counter machine reaches only finitely many configurations when started in a given location with all counters $0$ cannot be decided.

**Theorem (Almagor and Yeshurun).** Under a standard effective encoding of machines, there is no algorithm that, given a [lossy counter machine](lossy-counter-machines.md) $M$ with counters $c_1, \dots, c_n$ and a location $\ell_0$ of $M$, decides whether the set $\mathrm{Post}^\ast(\langle \ell_0, 0, \dots, 0 \rangle)$ of configurations reachable from $\langle \ell_0, 0, \dots, 0 \rangle$ by runs of $M$ is finite.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness of reachability sets of lossy counter machines is Σ⁰₁-complete](finiteness-for-lossy-counter-machines-sigma01-complete.md): finiteness from an arbitrary configuration, the problem that reduces to this one.
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md): with the Σ⁰₁-hardness above.
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in its refereed version and in arXiv:2112.13716v1 (both CC BY 4.0): Lemma 3 (Section 4, p. 5) and its proof in Appendix A.2 (pp. 15–16), which reduces from finiteness of the reachability set of an arbitrary configuration, with the numbering and page numbers of the arXiv version. The source's zero test also requires the tested counter to be zero before the step (p. 5), unlike the lossy steps of the linked page; its proof in Appendix A.2 invokes the monotonicity of lossy steps (p. 16), which the lossy steps of the linked page have.
