# Model checking probabilistic hyperproperties of MDPs is undecidable

The logic PHL quantifies over schedulers of a Markov decision process and over paths of the induced Markov chains, and compares probabilities of LTL properties under the chosen schedulers. Its model checking problem is undecidable, already for formulas with existential scheduler quantifiers followed by universal path quantifiers and one probabilistic constraint.

**Setting (Dimitrova, Finkbeiner and Torfah).** An MDP $M = (S, \mathit{Act}, P, \iota, \mathit{AP}, L)$ has finitely many states and actions, transition probabilities $P(s, a, \cdot)$ with $\sum_{s'} P(s, a, s') \in \{0, 1\}$ (the action $a$ is disabled in $s$ when the sum is $0$), an initial distribution and a labeling with atomic propositions; a scheduler maps finite histories to distributions over the actions enabled in the last state and induces a Markov chain. PHL formulas over scheduler variables $\sigma$ and path variables $\pi : \sigma$ (a path of the chain induced by $\sigma$) are

$$
\Phi ::= \forall \sigma.\, \Phi \mid \Phi \wedge \Phi \mid \neg \Phi \mid \psi \mid E \bowtie c,
$$

where $\psi$ is a HyperCTL$^*$ formula over atoms $a_\pi$, built with $\wedge$, $\neg$, next, until and path quantifiers $\forall \pi : \sigma$; $E ::= \mathbb{P}(\varphi) \mid E + E \mid c \cdot E$ is a probability expression over LTL formulas $\varphi$ with atoms $a_\sigma$; $c \in \mathbb{Q}$ and $\bowtie$ is a comparison. The model checking problem asks, given a finite MDP with rational transition probabilities and initial distribution and a closed well-formed PHL formula with rational constants, whether the MDP satisfies it.

**Theorem (Dimitrova, Finkbeiner and Torfah).** The model checking problem for PHL is undecidable. It remains undecidable for formulas of the form

$$
\exists \sigma_1 \dots \exists \sigma_n.\ \bigl((\forall \pi_1 : \sigma_1 \dots \forall \pi_n : \sigma_n.\ \psi) \wedge E \bowtie c\bigr)
$$

and, dually, for formulas $\forall \sigma_1 \dots \forall \sigma_n.\ \bigl((\forall \pi_1 : \sigma_1 \dots \forall \pi_n : \sigma_n.\ \psi) \to E \bowtie c\bigr)$.

The schedulers range over all (history-dependent, randomized) schedulers. The paper gives approximate and bounded model checking procedures instead of an exact algorithm.

## Depends on

- [Markov decision processes and adversaries](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/markov-decision-processes-and-adversaries.md)
- [Discrete-time Markov chains](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [HyperCTL*](../../../../Logic/temporal-logic/temporal-specification/hyperctl-star.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Büchi nonemptiness is equivalent to a one-scheduler test](single-scheduler-buchi-reduction.md)
- [Büchi nonemptiness is equivalent to a two-scheduler test](two-scheduler-buchi-reduction.md)

## Expansion

The [one-scheduler reduction](single-scheduler-buchi-reduction.md) uses the [letter-recording MDP](letter-recording-buchi-mdp.md): the scheduler selects input letters, the transitions simulate the automaton, and path agreement forces a single word on all supported executions. The probability of infinitely many accepting visits is positive exactly when the chosen word has positive acceptance probability. For the existential fragment with universal path quantifiers, the [two-scheduler reduction](two-scheduler-buchi-reduction.md) uses a [two-branch MDP](two-branch-buchi-mdp.md) to separate word generation from probabilistic simulation.

The external premise is Baier, Bertrand and Größer’s undecidability result for testing whether a rational probabilistic Büchi automaton has an infinite input word with positive acceptance probability, cited as reference [5] in Section 3.6. The [limsup and liminf automata entry](../../../../TheoryOfComputation/omega-automata-and-games/probabilistic-buchi-automata/emptiness-and-universality-of-probabilistic.md) is related; the exact positive-probability Büchi premise still needs a verified proof dependency. The universal fragment also uses the separate duality step of Appendix B, Corollary 1: negating the existential test leaves the universal path condition intact as the antecedent and replaces the probability comparison with its complement.

## Sources

- Rayna Dimitrova, Bernd Finkbeiner and Hazem Torfah, "Probabilistic Hyperproperties of Markov Decision Processes", Automated Technology for Verification and Analysis (ATVA 2020), Lecture Notes in Computer Science 12302, pp. 484–500, Springer, 2020, <https://doi.org/10.1007/978-3-030-59152-6_27>; the syntax of Section 3, Theorem 1 (undecidability of PHL model checking) with its proof in Section 3, and Theorem 6 and Corollary 1 of the appendix (the existential and universal forms) of arXiv:2005.03362v3 (the copy read), <https://arxiv.org/abs/2005.03362v3>.
