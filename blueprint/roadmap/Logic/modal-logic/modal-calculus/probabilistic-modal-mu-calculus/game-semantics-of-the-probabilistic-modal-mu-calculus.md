# Denotational and game semantics of pLμ coincide on all PLTSs

In the ordinary μ-calculus, a formula holds at a state exactly when one player wins a parity game played on pairs of states and subformulas.

The probabilistic μ-calculus has the same operational reading, with a third player, Nature, resolving probabilistic choices: the value of a formula at a state is the value of a two-player stochastic parity game. This equivalence holds on every probabilistic labelled transition system, whatever the cardinality of its state set and of its transition relations.

**Two-player stochastic games.** An arena has states partitioned into those of Player 1, Player 2 and Nature, an edge relation, and for each Nature state a distribution on its successors with support equal to its successor set. A *parity structure* assigns priorities from a finite set of natural numbers to states and rewards in $[0,1]$ to terminal states; the payoff of a finite completed play is the reward of its last state, and of an infinite play is $1$ if the greatest priority seen infinitely often is even and $0$ otherwise. For strategies $\sigma_1,\sigma_2$ (deterministic, with unbounded memory) and a start state $s$, $E(M^{s}_{\sigma_1,\sigma_2})$ is the expected payoff. The *lower* and *upper values* are $\mathrm{Val}_{\downarrow}(s)=\sup_{\sigma_1}\inf_{\sigma_2}E(M^{s}_{\sigma_1,\sigma_2})$ and $\mathrm{Val}_{\uparrow}(s)=\inf_{\sigma_2}\sup_{\sigma_1}E(M^{s}_{\sigma_1,\sigma_2})$; the game is *determined* at $s$ if they coincide.

**The pLμ game.** Fix a PLTS (with a countable set of labels and a set of states of arbitrary cardinality), a formula $F$ in normal form (every binder binds a distinct variable, no variable both free and bound) and an interpretation $\rho$. The game $\mathcal{G}^{F}_{\rho}$ has states $\langle p,G\rangle$ and $\langle d,G\rangle$ for subformulas $G$ of $F$:

- at $\langle p,G\vee H\rangle$ Player 1, and at $\langle p,G\wedge H\rangle$ Player 2, chooses $\langle p,G\rangle$ or $\langle p,H\rangle$;
- at $\langle p,\langle a\rangle G\rangle$ Player 1, and at $\langle p,[a]G\rangle$ Player 2, chooses a transition $p\xrightarrow{a}d$ and moves to $\langle d,G\rangle$, where Nature moves to $\langle q,G\rangle$ with probability $d(q)$;
- $\langle p,\mu X.G\rangle$ and $\langle p,\nu X.G\rangle$ move to $\langle p,G\rangle$, and so does $\langle p,X\rangle$ when $X$ is bound by $\mu X.G$ or $\nu X.G$;
- states $\langle p,X\rangle$ with $X$ a $\mu$-variable get odd priorities and with $X$ a $\nu$-variable even priorities, outer variables getting larger priorities, all other states priority $0$;
- terminal states: $\langle p,X\rangle$ with $X$ free has reward $\rho(X)(p)$; a stuck $\langle p,\langle a\rangle G\rangle$ has reward $0$ and a stuck $\langle p,[a]G\rangle$ reward $1$.

**Theorem.** For every PLTS, every pLμ formula $F$, interpretation $\rho$ and state $p$,
$[\![F]\!]_\rho(p)=\mathrm{Val}_{\downarrow}(\mathcal{G}^{F}_{\rho})(\langle p,F\rangle)=\mathrm{Val}_{\uparrow}(\mathcal{G}^{F}_{\rho})(\langle p,F\rangle)$.
In particular every pLμ game is determined.

**Why it is not routine.** On finite PLTSs the equivalence was proved earlier by McIver and Morgan, using optimal memoryless strategies. On infinite PLTSs such strategies can fail to exist: there are stochastic parity games with countably many states in which neither player has an optimal strategy, nor even a memoryless $\varepsilon$-optimal one. Moreover, a state $\langle p,\langle a\rangle G\rangle$ or $\langle p,[a]G\rangle$ has one successor for each transition $p\xrightarrow{a}d$, so in a PLTS with uncountably many $a$-transitions from $p$ it has uncountably many successors, and Martin's determinacy theorem for games whose states have countably many successors does not apply directly; Nature states still have countably many successors, since distributions have countable support. The proof proceeds instead by an unfolding induction.

**Extension and its hypothesis.** For the extension pLμ⊙ with product and coproduct, interpreted over PLTSs with countably many states and countably many $a$-transitions from each state, the game semantics uses 2½-player meta-parity games in which coproduct and product states split a play into independent concurrent subplays; the corresponding equivalence of denotational and game semantics is proved in ZFC together with Martin's Axiom at $\aleph_1$, a hypothesis that implies the negation of the continuum hypothesis.

## Depends on

- [The probabilistic (quantitative) modal μ-calculus pLμ](probabilistic-modal-mu-calculus.md)

## Proof depends on

- [The probabilistic (quantitative) modal μ-calculus pLμ](probabilistic-modal-mu-calculus.md)

## Expansion

Mio proves the equivalence by induction on the formula (§6). Proposition 4.19 gives the one-step equations for both game values: terminal reward, supremum at Player 1 states, infimum at Player 2 states, and expected successor value at Nature states. At a fixed-point binder the proof unfolds the game; it does not obtain determinacy for arbitrary branching from Theorem 4.14. Separate the value equations and the strategy argument for fixed-point unfolding as proof prerequisites.

## Sources

- M. Mio, "On the equivalence of game and denotational semantics for the probabilistic μ-calculus", *Logical Methods in Computer Science* 8(2:07) (2012), 1–21, doi:[10.2168/LMCS-8(2:7)2012](https://doi.org/10.2168/LMCS-8(2:7)2012), abstract and §1 (finite case due to McIver and Morgan; the infinite case was open), §2, Definitions 2.1–2.2 (discrete distributions; PLTSs with countable labels and arbitrary state sets), §3, Definition 3.2 (normal form), §4, Definitions 4.2–4.17 (arenas, payoffs, strategies, lower and upper values, determinacy, parity structures), Theorem 4.14 (Martin's determinacy for games with countably many successors per state), Proposition 4.18 (no optimal or memoryless ε-optimal strategies in general), Proposition 4.19 (one-step fixed-point equations for the two game values), §5 (the pLμ game, its priorities and terminal rewards; the remark that game states may have uncountably many successors) and Theorem 5.1, §6 (unfolding proof).
- M. Mio, "Probabilistic modal μ-calculus with independent product", *Logical Methods in Computer Science* 8(4:18) (2012), 1–36, doi:[10.2168/LMCS-8(4:18)2012](https://doi.org/10.2168/LMCS-8(4:18)2012), abstract, §2, Definition 2.2 (countable PLTSs) and Theorem 2.10 with the remark that Martin's Axiom at ℵ1 implies the negation of the continuum hypothesis, §4 (2½-player tree and meta-parity games) and Theorem 5.5 (equivalence for pLμ⊙ under MA$_{\aleph_1}$).
