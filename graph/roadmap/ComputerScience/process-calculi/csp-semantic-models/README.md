# CSP semantic models

The semantic models of Hoare's Communicating Sequential Processes in Roscoe's presentation: the operational semantics as a labelled transition system, the traces, stable failures and failures-divergences models with their refinement orders, deterministic processes, and the agreement of the operational and denotational semantics.

For a term $P$ of the core grammar, which omits the Boolean conditional, the denotations $S_T[\![P]\!]\rho$, $S_F[\![P]\!]\rho$ and $S_N[\![P]\!]\rho$ take values in $\mathcal T$, $\mathcal F$ and $\mathcal N$, respectively. In each case the environment $\rho$ assigns values in the corresponding space to the free process identifiers. The operator clauses combine the denotations of subterms. Recursion selects a least fixed point, using inclusion for traces, componentwise inclusion for stable failures and failures-divergences refinement for $\mathcal N$.

In $\mathcal T$ and $\mathcal F$ the nonrecursive operators lift relations on individual behaviours to sets of behaviours. In $\mathcal N$ hiding can infer divergence when all finite prefixes of an infinite word are traces and only finitely many events in the word remain visible. Roscoe restricts the agreement with operational semantics for $\mathcal N$ to finitely nondeterministic CSP: no hiding of an infinite set, no infinite-to-one renaming and no nondeterministic choice over an infinite set.

Source: A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall, 1997, [author's 2005 revision](https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf), §8.2, pp. 186–187 (including Theorem 8.2.1) and 193–194, §8.3.2, pp. 201–207, §8.4, pp. 213–215, and §9.4, pp. 243–246.

- [The operational semantics of CSP](csp-operational-semantics.md)
- [Traces, failures and divergences of a process](traces-failures-and-divergences-of-a-process.md)
- [The traces model of CSP](the-traces-model.md)
- [Trace semantics of the CSP operators](trace-semantics-of-the-csp-operators.md)
- [The stable failures model of CSP](the-stable-failures-model.md)
- [Stable failures semantics of the CSP operators](stable-failures-semantics-of-the-csp-operators.md)
- [The failures-divergences model of CSP](the-failures-divergences-model.md)
- [The failures-divergences model is a complete partial order](failures-divergences-model-is-a-cpo.md)
- [The stable failures model is a complete lattice](stable-failures-model-is-a-complete-lattice.md)
- [Failures-divergences semantics of the CSP operators](failures-divergences-semantics-of-the-csp-operators.md)
- [CSP operators are monotone and continuous over the failures-divergences model](csp-operators-are-monotone-over-failures-divergences.md)
- [Kőnig's lemma for inverse systems](konig-s-lemma-for-inverse-systems.md)
- [CSP operators are continuous over the stable failures model](csp-operators-are-continuous-over-stable-failures.md)
- [Deterministic processes in CSP](deterministic-processes.md)
- [Deterministic processes are the maximal processes under refinement](deterministic-processes-are-maximal.md)
- [Congruence of the operational and denotational semantics of CSP](congruence-of-operational-and-denotational-csp.md)
- [Trace membership](mem-csp-traces-iff.md)
- [Failure membership](mem-csp-failures-iff.md)
- [Divergence membership](mem-csp-divergences-iff.md)
- [Flooded trace membership](mem-csp-flooded-traces-iff.md)
- [Flooded failure membership](mem-csp-flooded-failures-iff.md)
