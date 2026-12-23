# Regularity of labeled Petri net languages is undecidable

It is undecidable whether the language of a labeled Petri net with respect to a final marking is a regular language, although regularity of the trace sets of unlabeled nets is decidable.

**Regularity problem.** For a labeled ordinary [Petri net](../../../place-transition-petri-nets.md) $(N, M_0)$ (all arcs of weight $1$, as in the survey's Section 2) with labeling $\ell$ and a final marking $M^f$, the language is $L(N, M_0, M^f) = \{\ell(\sigma) : M_0 \xrightarrow{\sigma} M^f\}$. The regularity problem for languages of labeled nets asks, given $(N, M_0)$, $\ell$ and $M^f$, whether this language is regular.

**Theorem (Valk and Vidal-Naquet).** The regularity problem for languages of labeled ordinary Petri nets is undecidable.

By contrast, it is decidable whether the trace set (the set of all firing sequences from $M_0$) of an unlabeled Petri net is regular (Ginzburg and Yoeli; Valk and Vidal-Naquet), and context-freeness of such trace sets is decidable (Schwer).

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Language denoted by a regular expression](../../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Regularity of the languages of history-deterministic 2-VASS is undecidable, in the reachability semantics](../../../../../../TheoryOfComputation/undecidable-problems/counter-and-vector-addition-systems/history-deterministic-vector-addition-systems/regularity-of-hd-two-vass-languages.md)
- [Simulating a VASS by an ordinary Petri net with one final marking](vass-languages-in-ordinary-petri-nets/one-final-marking.md)
- [Kleene's theorem](../../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Decidability transfers along mapping reductions](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Javier Esparza and Mogens Nielsen, "Decidability issues for Petri nets: a survey", *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994; read as arXiv:2411.01592v1, <https://arxiv.org/abs/2411.01592v1>: Section 2 (languages of labeled nets) and Section 3, paragraph "Regularity and context-freeness", of arXiv:2411.01592v1, which states the result.
- Sougata Bose, David Purser and Patrick Totzke, [*History-Deterministic Vector Addition Systems*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol279-concur2023/LIPIcs.CONCUR.2023.18/LIPIcs.CONCUR.2023.18.pdf), CONCUR 2023, LIPIcs 279, article 18, §2, pp. 18:3–18:4, Definition 12 and Lemma 13, p. 18:10, and §5.3, proof of Theorem 20, pp. 18:14–18:15. The authors reduce finiteness of the set of configurations visited by a two-counter machine to regularity for history-deterministic two-dimensional VASS. The last paragraph treats acceptance in a final state with both counters zero. The separate conversion to a unit-weight net with one final marking is derived here.
