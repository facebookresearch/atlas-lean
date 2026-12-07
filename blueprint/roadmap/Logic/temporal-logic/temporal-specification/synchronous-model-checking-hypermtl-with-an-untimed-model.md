# Synchronous model checking of HyperMTL with an untimed model and a metric-interval-automaton specification

In the synchronous semantics, model checking $\exists^*\forall^*$-HyperMTL stays undecidable when the model is untimed and the quantifier-free part of the specification translates into a metric interval automaton. A metric interval automaton is a one-clock timed automaton with non-singular guards that resets its clock whenever it tests it.

**Setting.** Use the synchronous mode of the [finite timed HyperMTL model-checking judgment](finite-timed-hypermtl-model-checking.md). The model is *untimed* when it is a timed automaton without clocks, that is, a finite automaton over $2^{AP}$ read on timed words. A *metric interval automaton* is a one-clock timed automaton with two properties:
- *non-singular*: no guard is satisfied by exactly one clock value (for example, $x \ge 1 \wedge x \le 1$ is excluded);
- *reset-on-testing*: every transition whose guard is not $\top$ resets the clock.

For a specification $\phi=\exists\pi_1\cdots\forall\pi_k\,\psi$, "$\psi$ translates into a metric interval automaton" means that some metric interval automaton accepts exactly the satisfying assignments of $\psi$. Here an assignment of $k$ traces with the same event timestamps is read as a single timed word over the product alphabet $(2^{AP})^k$, whose $i$-th component at each timestamp is the label of the $i$-th trace. This is how Section 5 of the source uses the phrase; the source gives no separate formal definition.

**Theorem (Ho, Zhou and Jones).** In the synchronous semantics, model checking closed $\exists^*\forall^*$-HyperMTL formulas $\phi=\exists\pi_1\cdots\forall\pi_k\,\psi$ against untimed models is undecidable when $\psi$ translates into a metric interval automaton (Proposition 19 of the source).

## Remarks

*Restrictions in the preprint proof sketch.* The specification has the prefix $\exists\pi_a\,\forall\pi_b\,\forall\pi_c$. All timing sits in the quantifier-free part; in the conjunct the source displays, it is expressed with the past operator $\mathsf H_I$ for $I=(1,\infty)$ and $I=[0,1)$. Here $\mathsf H_I\,\chi$ holds at time $t$ when the last event before $t$ satisfying $\chi$ lies at a distance in $I$. The model has no clock.

*Commentary, not part of this target.* Proposition 18 of the source gives the decidable counterpart: in the synchronous semantics with an untimed model, model checking is decidable in two cases.
- $\forall^*\exists^*$, when the quantifier-free part translates into a metric interval automaton.
- $\exists^*\forall^*$, when its negation does.

That proof relies on metric interval automata being determinisable (Ferrère) and closed under projection. So for $\exists^*\forall^*$ formulas it matters whether $\psi$ or $\neg\psi$ is the metric interval automaton. Table 1 of the source lists Proposition 19 under the non-singular and reset-on-testing columns separately, while the proposition's statement asks for both; this page follows the statement. Satisfiability is a different problem and is not addressed here.

## Depends on

- [Model checking a finite timed automaton against HyperMTL](finite-timed-hypermtl-model-checking.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Undecidability of channel-machine halting and the reduction that transfers timing into the specification (outlined below; the full construction and translation proof are not yet linked).

## Expansion

**Reduction.** The extended preprint sketches how to reduce halting for deterministic channel machines (Brand and Zafiropulo). It adapts the construction in the proof of [the one-clock synchronous theorem](synchronous-model-checking-hypermtl-with-a-one-clock-model.md), not the theorem itself, moving the timing back from the model into the specification.

**The model.** It gets a new initial location with a silent transition, silent self-loops at the start and halting locations, and untimed probe paths $p^3$ then $q^3$ and $p^4$ then $q^4$, plus a single event $q^5$. It has no clock constraints.

**The formula.** The quantifier-free part $\psi''$ of $\exists\pi_a\,\forall\pi_b\,\forall\pi_c\,\psi''$ uses conditions such as "the probe $q^3$ occurs more than one time unit after $p^3$" and "the probe $q^4$ occurs less than one time unit after $p^4$". It uses them to require that every read in $\pi_a$ is matched by an earlier write of the same message at distance exactly one. These timing conditions are written with $\mathsf H_{(1,\infty)}$ and $\mathsf H_{[0,1)}$ on probe events, and the source states that $\psi''$ translates into a metric interval automaton.

**Missing steps and prerequisites.**
- *Halting for channel machines.* Its undecidability has no page yet; it is a named missing prerequisite.
- *The proof itself.* The source gives only a sketch, with one representative conjunct of $\psi''$ ("e.g.") and the claim that $\psi''$ translates into a metric interval automaton. To formalize the sketched reduction, supply the full construction and prove that the specification admits the required automaton translation.
- *The translation notion.* What it means for a quantifier-free part to "translate into" an automaton needs the product-alphabet encoding to be fixed.

## Sources

- H.-M. Ho, R. Zhou and T. M. Jones, [*On Verifying Timed Hyperproperties*](https://doi.org/10.4230/LIPIcs.TIME.2019.20), TIME 2019, LIPIcs 147, article 20, §5, metric interval automata and Proposition 18, p. 20:14; Proposition 19 and Table 1, p. 20:15. The conference text points back to Theorem 14 but does not display the proof of Proposition 19.
- The [extended preprint](https://arxiv.org/abs/1812.10005v1), §5, Proposition 15 and the accompanying sketch, p. 13, gives the additional model and formula details described above.
- H.-M. Ho, R. Zhou and T. M. Jones, "Timed hyperproperties", *Information and Computation* 280, article 104639, 2021, doi:[10.1016/j.ic.2020.104639](https://doi.org/10.1016/j.ic.2020.104639), the journal version (not compared).
