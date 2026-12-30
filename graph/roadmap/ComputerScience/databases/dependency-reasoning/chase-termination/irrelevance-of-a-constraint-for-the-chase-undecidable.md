# Irrelevance of a constraint for the chase is undecidable

A constraint is irrelevant for chasing a given instance if no chase sequence ever fires it; discarding irrelevant constraints could certify chase termination for that instance. Deciding whether a given tuple-generating dependency is irrelevant is undecidable.

**Setting (Meier, Schmidt and Lausen).** Constraints are tuple-generating dependencies (TGDs) and equality-generating dependencies (EGDs). The (standard) chase of an instance $I$ with a finite set $\Sigma$ of constraints repeatedly applies a step $I_j \xrightarrow{\alpha, \bar{a}} I_{j+1}$ that fires a constraint $\alpha \in \Sigma$ on a tuple $\bar{a}$ whose body matches but whose head is not yet satisfied, adding head atoms with fresh nulls (TGD) or equating terms (EGD). A constraint $\alpha \in \Sigma$ is *$(I, \Sigma)$-irrelevant* if there is no chase sequence $I \xrightarrow{\alpha_1, \bar{a}_1} \cdots$ starting from $I$ in which $\alpha$ eventually fires.

**Theorem (Meier, Schmidt and Lausen).** Given a set $\Sigma$ of constraints, a constraint $\alpha \in \Sigma$ and an instance $I$, it is undecidable whether $\alpha$ is $(I, \Sigma)$-irrelevant.

The paper's motivation is a data-dependent termination guarantee: if the constraints that remain after removing $(I, \Sigma)$-irrelevant ones lie in a level $T[k]$, $k \ge 2$, of its stratification-based termination hierarchy, the chase of $I$ with $\Sigma$ terminates. The theorem shows that the irrelevant constraints cannot be computed exactly, so the paper works with sufficient conditions.

## Depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Relational signature for the chase computation grid](chase-grid-signature.md)
- [The chase grid initialization rule fires exactly once](chase-grid-seed-fires-once.md)
- [The observer rule for a designated machine transition](chase-transition-observer-rule.md)
- [Tape-copy rules for the chase computation grid](chase-grid-tape-copy-rules.md)

## Expansion

Reduce halting to deciding whether a Turing machine started on empty input reaches a designated transition $t$. The chase reduction uses the computation-grid signature, the initialization rule that fires exactly once, the observer $\alpha_t$ from the family $A_\delta(x)\to B_\delta(x)$, and the left- and right-copy rule schemas.

Complete the effective construction of $\Sigma_M$. Specify the well-formed transition TGDs that write the next tape symbol, update the head position and state, and produce $A_\delta$ markers, covering ordinary right moves, right moves past the end, left moves with their applicable boundary cases, and stationary moves. In Theorem 8's proof sketch, item 2 leaves the marker variable $w'$ unbound, item 3 places the blank edge and the end-marker edge at the same starting vertex, and items 4–5 give no explicit rules. Specify the neighboring-symbol and copy-rule label ranges, including how boundary labels are handled.

Prove that the transition and copy rules together construct rows representing successive configurations and propagate the unchanged tape cells. Prove that every reached transition can produce its marker along a legal chase sequence, and that no chase order can produce a marker for a transition the machine does not reach. These two directions must establish that $\alpha_t$ fires in some standard chase from the empty instance exactly when $M$ reaches $t$ on empty input, so that irrelevance is the complementary case.

## Sources

- Michael Meier, Michael Schmidt and Georg Lausen, "On chase termination beyond stratification", Proceedings of the VLDB Endowment 2(1), pp. 970–981, 2009, <https://doi.org/10.14778/1687627.1687737>; the definition of $(I, \Sigma)$-irrelevance, Lemma 4 (termination after removing irrelevant constraints), Theorem 8 with its proof sketch and Proposition 7 (a sufficient condition for irrelevance) in Section 4.1, "Static Termination Guarantees", of Section 4, "Data-dependent Termination" of arXiv:0906.4228v2, read at <https://arxiv.org/abs/0906.4228v2>.
