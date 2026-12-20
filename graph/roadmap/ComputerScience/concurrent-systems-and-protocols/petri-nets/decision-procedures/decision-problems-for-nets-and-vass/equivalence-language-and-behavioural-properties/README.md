# Equivalence, language and behavioural properties of Petri nets

Undecidable equivalence, language, detectability, long-run and logical properties of Petri nets and vector addition systems.

- [Accordance of open nets with unbounded message queues is undecidable](accordance-of-open-nets-undecidable.md)
- [Bisimilarity of labeled Petri nets is undecidable](bisimilarity-of-labeled-petri-nets.md)
- [Whether a one-counter VASS language is boundedly ambiguous is undecidable](bounded-ambiguity-of-one-counter-vass-languages.md)
- [Bounded Petri net synthesis from modal transition systems is undecidable](bounded-petri-net-synthesis-from-modal-transition-systems.md)
- [Equality of refined covers of vector addition systems is undecidable](equality-of-refined-covers-of-vas-undecidable.md)
- [Fair firing sequences of Petri nets](fair-firing-sequences.md)
- [Lookahead fairness of Petri net firing sequences](i-fair-firing-sequences.md)
- [Non-termination of infinite-branching counter machines is Σ¹₁-complete](infinite-branching-counter-machine-nontermination.md)
- [Fair non-termination for selected singleton sets is Σ¹₁-hard](singleton-fairness-hardness.md)
- [Fair non-termination of weighted Petri nets is Σ¹₁-complete](fair-nontermination-completeness.md)
- [Fair non-termination with fixed finite lookahead is Σ¹₁-complete](finite-lookahead-fair-nontermination.md)
- [Fair non-termination of ordinary Petri nets is Σ¹₁-complete](ordinary-net-fair-nontermination.md)
- [Undecidability of finite-lookahead fair non-termination for ordinary nets](ordinary-net-i-fair-nontermination.md)
- [First-order model checking of Petri net reachability graphs is undecidable](first-order-model-checking-of-reachability-graphs.md)
- [A grid-free 1-safe Petri net with undecidable MSO theory](grid-free-safe-net-with-undecidable-mso-theory.md)
- [Language and trace equivalence of labeled Petri nets are undecidable](language-and-trace-equivalence-are-undecidable.md)
- [Long-run average cost of natural-valued VASS is undecidable](long-run-average-cost-of-natural-valued-vass-undecidable.md)
- [Equality of reachability sets of Petri nets is undecidable](marking-equivalence-is-undecidable.md)
- [The multi-dimensional long-run average problem for natural-valued VASS is undecidable](multi-dimensional-long-run-average-of-vass.md)
- [Topological and ambiguity properties of blind-counter ω-languages are undecidable](properties-of-blind-counter-omega-languages-undecidable.md)
- [Inclusion of reachability sets of Petri nets is undecidable](reachability-set-inclusion-is-undecidable.md)
- [Regularity of labeled Petri net languages is undecidable](regularity-of-labeled-petri-net-languages.md)
- [Weak approximate detectability of labeled Petri nets is undecidable](weak-approximate-detectability-of-labeled-petri.md)
- [Weak detectability of labeled Petri nets is undecidable](weak-detectability-of-labeled-petri-nets-undecidable.md)
- [Event structure](event-structure.md)
- [Configuration domain of an event structure](event-structure-domain.md)
- [Hairing of an event structure](event-structure-hairing.md)
- [Treewidth of a graph](graph-treewidth.md)

## Non-termination under fairness assumptions

For ordinary nets (all arcs of weight one), Esparza and Nielsen compare the
conditions under which an infinite firing sequence can start at the initial
marking. If the set of reachable markings is finite, the net is *bounded*.
On bounded nets fair non-termination is decidable but not primitive recursive.

An *impartial* sequence fires every transition infinitely often. Deciding
whether one exists reduces in polynomial time to boundedness. A *just*
sequence must fire a transition infinitely often if, from some point on,
every marking in the sequence enables it. The existence of a just sequence
is decidable, as the survey reports of Jančar's result, but at least as hard
as reaching a given marking. In contrast to fixed finite lookahead,
$\infty$-fair non-termination is decidable by a polynomial-time reduction
to reachability.

Source: Javier Esparza and Mogens Nielsen, ["Decidability issues for Petri nets: a survey"](https://arxiv.org/abs/2411.01592v1), *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994, read as arXiv:2411.01592v1, §2, p. 2, and §3, “Boundedness”, p. 4, “Reachability”, p. 5, and “Non-termination”, pp. 8–9.
