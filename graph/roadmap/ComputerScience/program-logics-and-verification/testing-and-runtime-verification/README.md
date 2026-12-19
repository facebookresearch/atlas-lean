# Testing and runtime verification

A prefix can be non-bad without being good. For example, take a finite set of
atoms containing $a$ and let each letter be the set of atoms true at that step.
The safety property $\mathbf{G}\,a$ requires $a$ at every step. It has bad
prefixes but no good ones (K. Havelund and D. Peled, *On monitoring linear temporal properties*,
*Formal Methods in System Design*, published online
2023, [author copy](https://www.havelund.com/Publications/fmsd-clarke-2023.pdf),
§§2.2 and 3, PDF pp. 5 and 7-8, the entry for $\Box p$ before Figure 1).

A related result is the safety-liveness decomposition. For every nonempty
state set $S$ and every $P \subseteq S^\omega$, there exist $A$ and $B$ such that
$A$ is a safety property, $B$ is a liveness property, and $P = A \cap B$. Here
liveness means that every finite sequence of states has an infinite extension
satisfying the property (B. Alpern and
F. B. Schneider, "Defining liveness", *Information Processing Letters* 21(4),
1985, [author copy](https://www.cs.cornell.edu/info/people/fbs/publications/DefLiveness.pdf),
§§2-3, p. 182, and §4, Theorem 1, p. 184).

- [Good and bad prefixes of infinite words](good-and-bad-prefixes.md)
- [Persistence of good and bad prefixes](persistence-of-good-and-bad-prefixes.md)
- [Safety and co-safety languages](safety-and-co-safety-languages.md)
- [Untimed monitorability of infinite-word languages](untimed-monitorability.md)
- [Monitorability of safety and co-safety languages](monitorability-of-safety-languages.md)
- [Monitorability of safety and co-safety formulas in LTL](monitorability-of-safety-ltl.md)
- [A finite automaton for non-bad prefixes of a safety language](automaton-for-non-bad-prefixes.md)
- [Bounded-exhaustive checking](bounded-exhaustive-checking/README.md)

- [Subsumption between control-flow coverage criteria](subsumption-between-control-flow-coverage.md)
- [Characterization sets of finite-state machines](characterization-sets-of-minimal-finite-state.md)
- [Substitution lemma for arithmetic expressions](substitution-lemma-for-arithmetic-expressions.md)
- [Substitution lemma for Boolean expressions](substitution-lemma-for-boolean-expressions.md)
- [Counted executions erase to big-step executions](counted-executions-erase-to-big-step-executions.md)
- [Soundness of bounded symbolic execution](soundness-of-bounded-symbolic-execution.md)
- [Bounded completeness of symbolic execution](bounded-completeness-of-symbolic-execution.md)
- [Symbolic execution leaves cover every initial state](symbolic-execution-leaves-cover-every-state.md)
- [Cut-off symbolic paths have full cost](cut-off-paths-have-full-cost.md)
- [Budget exhaustion without a terminated path](budget-exhaustion-without-a-terminated-path.md)
- [The W-method gives complete test suites](the-w-method-gives-complete-test-suites.md)
- [Three-valued semantics of LTL on finite prefixes](three-valued-semantics-of-ltl-on-finite-prefixes.md)
- [Conformance of finite-state machines and fault domains](conformance-of-finite-state-machines-and-fault.md)
- [The ioco conformance relation](the-ioco-conformance-relation.md)
- [Soundness of ioco test generation](soundness-of-ioco-test-generation.md)
- [Prefix Verdict eq satisfied iff](prefix-verdict-eq-satisfied-iff.md)
- [Prefix Verdict eq violated iff](prefix-verdict-eq-violated-iff.md)
- [Prefix Verdict eq inconclusive iff](prefix-verdict-eq-inconclusive-iff.md)
- [Persistence of definite verdicts](prefix-verdict-append-of-definite.md)
- [Path](path.md)
- [Statement Coverage](statement-coverage.md)
- [Branch Coverage](branch-coverage.md)
- [Subsumes](subsumes.md)
- [Evaluations](evaluations.md)
- [Condition Coverage](condition-coverage.md)
- [Multiple Condition Coverage](multiple-condition-coverage.md)
- [Mem after nil](mem-after-nil.md)
- [Length run Out](length-run-out.md)
- [Conforms of passes](conforms-of-passes.md)
- [M Complete iff forall in Fault Domain](m-complete-iff-forall-in-fault-domain.md)
- [Satisfiability of data-free nfer specifications is undecidable](satisfiability-of-data-free-nfer-undecidable.md)
- [Supervisory control of discrete-event systems](supervisory-control-of-discrete-event-systems/README.md)
- [Test Case](test-case.md)
- [Step](step.md)
- [Passes](passes.md)
- [After Set](after-set.md)
- [Generated](generated.md)
- [Generated From](generated-from.md)
- [Passes pass](passes-pass.md)
- [Generated From pass](generated-from-pass.md)
- [Generated step closure](generated-step-closure.md)
- [Not generated fail](not-generated-fail.md)
- [Ioco tests sound](ioco-tests-sound.md)
