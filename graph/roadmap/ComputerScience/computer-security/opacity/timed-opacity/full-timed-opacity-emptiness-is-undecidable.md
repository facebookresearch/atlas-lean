# Full timed opacity emptiness is undecidable for parametric timed automata

It is undecidable whether some parameter valuation makes a parametric timed automaton fully opaque, that is, gives equal sets of execution times with and without the private location, already for automata with four clocks and two parameters.

**Theorem.** The full timed opacity emptiness problem (given a PTA $\mathcal{A}$, a private location $\ell_{priv}$ and a target location $\ell_f$, is the set of parameter valuations $v$ for which $v(\mathcal{A})$ is fully opaque with respect to $\ell_{priv}$ on the way to $\ell_f$ empty?) is undecidable for [parametric timed automata](timed-opacity-of-parametric-timed-automata.md) with at least 4 clocks and 2 parameters.

## Depends on

- [Timed opacity of parametric timed automata](timed-opacity-of-parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Time-bounded EF-emptiness of parametric timed automata is undecidable](../../../../TheoryOfComputation/omega-automata-and-games/timed-automata/parametric-timed-automata/time-bounded-ef-emptiness-of-parametric-timed-automata-is-undecidable.md)
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Exact-time reachability emptiness is undecidable for parametric timed automata](exact-time-reachability-is-undecidable.md)
- [The guarded public branch has exactly one completion time](public-branch-duration-is-one.md)

## Expansion

The linked bounded-time result gives undecidability with three clocks and two parameters at bound $1$. The linked exact-time result from Lemma 4 adds one clock $x$ that starts at zero and is never reset. Where Figure 8 puts the edge guarded by $x=1$ directly at the old target, the proof sketch inserts a fresh invariant-free waiting location so the old target's invariant cannot block delay until time $1$. The guarded edge enters a fresh sink $q$. The resulting instances have four clocks and two parameters, and $q$ can be entered only at elapsed time $1$.

Use these restricted instances in the reduction of Theorem 3. A fresh initial location $i$ with invariant $x=0$ branches into the exact-time automaton or into a public location $b$ with invariant true. The edge from $b$ to the new final location $f$ is guarded by $x=1$. The linked public-branch lemma gives the public duration set $\{1\}$ at every valuation. The remaining proof obligation is the private duration calculation. In these restricted instances impose the invariant $x=1$ at $q$, at the fresh private location $p$, and at $f$. Add the unguarded, reset-free path $q\to p\to f$. The invariant at $q$ preserves all prefixes up to entry into that noninitial sink, since entry is possible only at time $1$. The invariant at $f$ also preserves the public entry time because the public edge already requires $x=1$. No positive delay is possible at $q,p,f$, so the private duration set is $\{1\}$ if $q$ is reachable under the valuation and empty otherwise. The two duration sets are therefore equal exactly for valuations admitting entry into $q$, without adding a clock or parameter.

## Sources

- Étienne André, Didier Lime, Dylan Marinho and Jun Sun, "Guaranteeing timed opacity using parametric timed model checking", *ACM Transactions on Software Engineering and Methodology* 31(4), 36 pages, 2022, <https://doi.org/10.1145/3502851>; read as arXiv:2206.05438v1, <https://arxiv.org/abs/2206.05438v1>: Lemma 4 and Theorem 3 of that version, with their proofs (Section 7.1).
