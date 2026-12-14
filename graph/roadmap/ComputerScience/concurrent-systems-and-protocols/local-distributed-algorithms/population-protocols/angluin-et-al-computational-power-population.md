# Angluin–Aspnes–Eisenstat–Ruppert: stably computable predicates are exactly the semilinear predicates

For two-way population protocols on the complete interaction graph, the predicates of the input counts, on populations of at least two agents, that can be stably computed under global fairness are exactly the semilinear predicates.

**Theorem (Angluin, Aspnes, Eisenstat and Ruppert, 2007).** Let $\Sigma$ be a finite input alphabet and $\mathrm{Pop}(\Sigma)$ the set of multisets over $\Sigma$ with at least two elements; populations have $n \ge 2$ agents, since an interaction needs two distinct agents (with one agent there would be no transition and no infinite execution). A *two-way population protocol* consists of a finite state set $Q$, a transition function $\delta : Q \times Q \to Q \times Q$, an initial state map $\iota : \Sigma \to Q$ and an output map $o : Q \to \{0, 1\}$. A configuration is a nonempty multiset $c$ of states; $c \to c'$ if $c$ contains states $q_1, q_2$ (two distinct agents) with $\delta(q_1, q_2) = (q_1', q_2')$ and $c' = c - q_1 - q_2 + q_1' + q_2'$. The input $x \in \mathrm{Pop}(\Sigma)$ starts from the configuration $\sum_{\sigma} x(\sigma) \, \iota(\sigma)$, and a configuration has output $b$ if every state $q$ present in it has $o(q) = b$. An infinite execution $c_0, c_1, \dots$ is *fair* if for every configuration $c'$ either $c' = c_j$ for infinitely many $j$ or some $c_j$ cannot reach $c'$. The protocol *stably computes* a predicate $\psi : \mathrm{Pop}(\Sigma) \to \{0, 1\}$ if, for every input $x$, every fair execution from the input configuration of $x$ eventually has output $\psi(x)$ forever. Then:

1. A predicate on $\mathrm{Pop}(\Sigma)$ is stably computable by a two-way population protocol if and only if it is semilinear.
The source also treats one-way communication models (with queued, immediate and delayed transmission, and immediate and delayed observation) and inputs that may change before stabilizing; those results need further definitions of the models and are not part of this statement.

## Expansion

That every semilinear predicate is stably computable is the earlier theorem of Angluin, Aspnes, Diamadi, Fischer and Peralta, which uses the closure of stably computable predicates under Boolean operations and explicit protocols for threshold and congruence predicates; the present theorem includes this direction. The new direction is that stable computability implies semilinearity. Its proof uses two properties of the two-way model: transitions act on pairs of agents, so a configuration of a subpopulation can evolve on its own, its transitions remaining transitions when other agents are added; and reachability is monotone under adding agents in this sense. With Dickson's lemma ($\mathbb{N}^d$ is well-quasi-ordered) these give a pumping lemma for stably computable predicates, from which the support of the predicate decomposes into finitely many cosets of monoids that need not be finitely generated; convexity arguments, with a separating hyperplane theorem and Carathéodory's theorem, then refine this into a finite covering by cosets of finitely generated monoids, that is, by linear sets, so the support is semilinear.

Key unstated prerequisites needed before this node is ready for formalization:

- The unified framework of configurations, reachability, fair executions, output-stable configurations and well-specified protocols, and the two-way and queued transmission models as instances of the abstract model.
- Semilinear sets as finite unions of linear sets, and their characterization by Presburger formulas and by Boolean combinations of threshold and modulo predicates.
- Dickson's lemma and its corollary that every subset of $\mathbb{N}^d$ has finitely many minimal elements.
- The pumping lemma, the monoid-coset decomposition of supports, and the finite-generation argument via separating hyperplanes and Carathéodory's theorem.

## Depends on

- [Semilinear set of vectors](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

- [Semilinear set of vectors](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)
- [Semilinear sets are the sets definable in Presburger arithmetic](../../petri-nets/decision-procedures/semilinear-sets-are-the-presburger-definable-sets.md)
- [Dickson's lemma for finite products of well-quasi-orders](../../petri-nets/decision-procedures/dickson-s-lemma.md)

## Sources

- Dana Angluin, James Aspnes, David Eisenstat and Eric Ruppert, "The computational power of population protocols", Distributed Computing 20(4) (2007), 279–304, [https://doi.org/10.1007/s00446-007-0040-2](https://doi.org/10.1007/s00446-007-0040-2) (main results; numbered locators on the next bullet).
- Dana Angluin, James Aspnes, David Eisenstat and Eric Ruppert, "The computational power of population protocols", arXiv version, [https://arxiv.org/abs/cs/0608084v1](https://arxiv.org/abs/cs/0608084v1) (unified framework in Section 4 and two-way model in Section 5.1; Theorem 1 in Section 8.1; Theorem 6 with Corollaries 7 and 8 in Section 9; summary of all models in Section 7, Figure 2).
