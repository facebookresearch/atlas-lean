# μ-automata have the expressive power of the modal μ-calculus

Disjunctive formulas are the formula side of an automaton model for transition systems of arbitrary branching, the μ-automata, and the two are inter-translatable.

A *μ-automaton* is a tuple $\mathcal{A} = \langle Q, \Sigma_p, \Sigma_a, q_0, \delta, \Omega\rangle$ with a finite set of states $Q$, finite alphabets $\Sigma_p$ of state labels and $\Sigma_a$ of actions, an initial state $q_0$, a transition function $\delta \colon Q \to \mathcal{P}\big(\Sigma_p \times (\Sigma_a \rightharpoonup \mathcal{P}(Q))\big)$, where $\Sigma_a \rightharpoonup \mathcal{P}(Q)$ denotes partial functions, and a priority function $\Omega \colon Q \to \mathbb{N}$. It runs on rooted transition systems whose states are labelled by elements of $\Sigma_p$. A run is a labelled tree with root $(q_0, s_0)$ such that at each node $(q, s)$ some $(p, f) \in \delta(q)$ has $p$ equal to the label of $s$ and, for every action $a$ in the domain of $f$, every $q_a \in f(a)$ has a child $(q_a, t)$ with $t$ an $a$-successor of $s$, and every $a$-successor $t$ of $s$ appears in a child $(q_a, t)$ with $q_a \in f(a)$. A run is accepting if on every infinite path the least priority occurring infinitely often is even.

**Theorem (Janin and Walukiewicz).** For every [disjunctive formula](cover-modality-and-disjunctive-mu-formulas.md) there is an equivalent μ-automaton, and for every μ-automaton one can construct an equivalent disjunctive formula. Combined with the [normal form theorem](disjunctive-normal-form-theorem-for-the-mu-calculus.md), μ-automata recognize exactly the properties of rooted transition systems definable in the modal μ-calculus, and they are closed under all connectives of the μ-calculus, including negation.

The transition $(p, f)$ is the automaton form of the cover construction: for each action in the domain of $f$, the successors are covered by the states $f(a)$ and each state of $f(a)$ is used. A closely related model, modal automata with transitions given by positive modal formulas of depth one, also has exactly the power of the μ-calculus.

## Depends on

- [The cover construction and disjunctive formulas of the modal μ-calculus](cover-modality-and-disjunctive-mu-formulas.md)

## Proof depends on

- [Every μ-calculus formula is equivalent to a disjunctive formula](disjunctive-normal-form-theorem-for-the-mu-calculus.md)
- [The cover construction and disjunctive formulas of the modal μ-calculus](cover-modality-and-disjunctive-mu-formulas.md)

## Expansion

A definition page for μ-automata and their runs should be split off; the two translations (Theorems 5.5 and 5.6) are separate results. Modal automata (the handbook's variant) deserve their own definition and equivalence page.

## Sources

- D. Janin and I. Walukiewicz, "Automata for the modal μ-calculus and related results", MFCS 1995, LNCS 969, 552–562; read in the extended version, BRICS Report RS-95-27 ([doi:10.7146/brics.v2i27.19929](https://doi.org/10.7146/brics.v2i27.19929), [PDF](https://www.brics.dk/RS/95/27/BRICS-RS-95-27.pdf)), whose numbering is cited here: Section 5, Definitions 5.1, 5.2 and 5.4 (μ-automata, restricted transition systems, runs and the parity acceptance condition), Theorems 5.5 and 5.6 (translations both ways) and Corollary 5.7 (closure).
- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 5.3 (modal automata with depth-one positive modal transition formulas and runs on transition systems of arbitrary branching) and Theorem 5.2 (modal automata and closed μ-calculus formulas are inter-translatable).
