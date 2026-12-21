# Uniform termination and repeated inevitability of lossy counter machines are Π⁰₁-complete

Termination of a lossy counter machine from a given configuration is decidable, but deciding whether it terminates from every configuration is $\Pi^0_1$-complete, and so is deciding whether every infinite run from a given configuration visits a given semilinear set infinitely often.

**Problems (Schnoebelen).** For a lossy counter machine $M$ with configurations $\mathit{Conf}$:

- *Uniform termination:* given $M$, does $M$ terminate from every configuration $\sigma \in \mathit{Conf}$, that is, are all runs from every configuration finite?
- *Repeated inevitability:* given $M$, an initial configuration $\sigma_0$ and a semilinear set $X \subseteq \mathit{Conf}$, does every infinite run from $\sigma_0$ visit $X$ infinitely many times (the ECTL formula $A F^\infty X$)? Finite runs are not considered here, so the zero-step run does not refute the property; the property fails exactly when some reachable loop avoids $X$.

A set of configurations is *semilinear* if it is a finite union of sets $\{\langle \ell, \vec{a} + k_1 \vec{b}_1 + \dots + k_m \vec{b}_m \rangle : k_1, \dots, k_m \in \mathbb{N}\}$; such sets are given as input by Presburger formulas or by bases and increments.

**Theorem (Schnoebelen).** Uniform termination and repeated inevitability are $\Pi^0_1$-complete for lossy counter machines.

Consequently the set of configurations from which $M$ must terminate, although downward closed and with decidable membership, cannot be computed (Corollary 4.6): no algorithm produces, uniformly from $M$, a finite representation of it.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [Π_n sets](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Semilinear sets are the sets definable in Presburger arithmetic](../../../petri-nets/decision-procedures/semilinear-sets-are-the-presburger-definable-sets.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [An infinite lossy run exists exactly when a loop is reachable](lossy-nontermination-reachable-loop.md)
- [Reliable loops correspond to lossy loops on a budget](budgeted-machine-loop-equivalence.md)

## Expansion

**Membership.** The reachable-loop criterion uses Dickson's lemma to find an ordered pair of configurations along an infinite run. Strong monotonicity permits lowering the final endpoint of that segment to its initial configuration. Thus the complement of uniform termination is $\exists s\; s\to^+s$, where $\to^+$ denotes a nonempty finite sequence of lossy steps. A finite loop can be enumerated and checked, giving a $\Sigma^0_1$ complement. For repeated inevitability, the finite witness is a reachable nonempty loop all of whose configurations lie outside $X$; the prefix reaching the loop may visit $X$. An infinite counterexample has a suffix outside $X$. Apply the ordered-pair argument in that suffix, lowering only the last step's endpoint to the earlier configuration. The intermediate configurations therefore remain outside $X$. Conversely, repeating the loop gives an infinite counterexample. The semilinear description makes avoidance checkable on the finite loop.

**Uniform termination hardness.** Between original control locations, completed reliable simulation blocks conserve the sum of the counters, including the budget. Losses strictly reduce the endpoint sum relative to that balance; individual steps inside a block need not conserve it. A sufficiently large budget permits any fixed reliable loop of the original machine, and a lossy loop at an original location preserves the total and therefore runs reliably. A loop starting at an intermediate location can be rotated to an original location, since intermediate locations only lead back to original locations and a terminal location cannot lie on a loop. Corollary 7.2 then reduces the existence of a reliable Minsky-machine loop from some configuration to failure of uniform termination. Its remaining prerequisite is the $\Sigma^0_1$-completeness of existence of such a reliable loop: Section 7.2 states this claim, but footnote 3 gives neither a proof nor a reference.

**Repeated inevitability hardness.** Corollary 7.2 treats only uniform termination. A reduction establishing $\Pi^0_1$-hardness for repeated inevitability from a specified initial configuration is a separate step.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, <https://doi.org/10.1007/978-3-642-15349-5_4>; Section 4.3 (problem definitions, Theorem 4.5 and Corollary 4.6), Section 2.4 (semilinear sets), Lemma 4.1, and Section 7.1–7.2 (Proposition 7.1, Corollary 7.2), read in the open-access copy at <http://www.lsv.fr/Publis/PAPERS/PDF/phs-rp10.pdf>.
