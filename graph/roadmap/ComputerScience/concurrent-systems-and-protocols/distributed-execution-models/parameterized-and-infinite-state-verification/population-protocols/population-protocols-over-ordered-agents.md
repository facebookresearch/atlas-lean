# Whether a population protocol over ordered agents is a decider is undecidable

For population protocols whose finite-state agents are totally ordered and whose transitions may test the agents' relative positions, it is undecidable whether the protocol always stabilizes to a consensus, already when the only test is the order $<$, or immediate-observation protocols use the successor relation; for classical unordered protocols the question is decidable.

**Setting (Blondin, Cadilhac, Courchesne, Guillou, Mascle and Vialard).** For a set $\mathcal N \subseteq 2^{\mathbb N \times \mathbb N}$ of *numerical predicates*, a population protocol in $\mathrm{PP}[\mathcal N]$ is $(Q, \Sigma, O, \Delta)$ with finitely many states $Q$, initial states $\Sigma \subseteq Q$, an opinion map $O : Q \to \{\top, \bot\}$, and transitions $q_1, q_2 \xrightarrow{P} q_3, q_4$ with $P \in \mathcal N$ or $P$ always true. A configuration is a word in $Q^+$, one state per agent in the order of the agents; a transition lets two distinct agents at positions $i$ and $j$ with $(i, j) \in P$, in states $q_1$ and $q_2$, move to $q_3$ and $q_4$. Initial configurations are words in $\Sigma^+$. A configuration is a *$b$-consensus* if all its states have opinion $b$, and *$b$-stable* if every configuration reachable from it is a $b$-consensus. A run is an infinite sequence of configurations in which each one follows from the previous one by a transition or, as in the source, by an implicit "no operation" step, so that every configuration can be extended into a run. A run is *fair* if every configuration reachable from a configuration that occurs infinitely often also occurs infinitely often. The protocol is a *decider* (also called well specified) if for every initial configuration $w$ there is $b \in \{\top, \bot\}$ such that every fair run from $w$ visits a $b$-stable configuration; equivalently, for every configuration $u$ reachable from $w$ there is a path from $u$ to a $b$-stable configuration. A protocol is *immediate-observation* if each transition changes the state of at most one agent; these form $\mathrm{IOPP}[\mathcal N]$. The predicate $<$ is $\{(i, j) : i < j\}$ and $+1$ is $\{(i, i + 1)\}$.

**Theorem (Blondin, Cadilhac, Courchesne, Guillou, Mascle and Vialard).** It is undecidable whether a given protocol of $\mathrm{PP}[<]$ is a decider, and likewise for $\mathrm{IOPP}[+1]$ and $\mathrm{PP}[+1]$.

For classical population protocols $\mathrm{PP}[\emptyset]$, being a decider is decidable (Esparza, Ganty, Leroux and Majumdar). For $\mathrm{IOPP}[<]$ the same paper shows the question decidable assuming a natural conjecture.

## Depends on


- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Population protocols over ordered agents](ordered-population-protocol.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Emptiness of a linear bounded automaton on computable input slices is undecidable](../../../../../TheoryOfComputation/undecidable-problems/emptiness-problem-for-linear-bounded-automata/exists-is-lba-not-computable-pred-forall.md)
- [Positive stable reachability reduces to failure of the decider property](emptiness-to-nondecider.md)
- [A successor handshake simulates one original protocol step](successor-handshake-step-simulation.md)
- [A language is decidable by a protocol exactly when both sides are semi-decidable](complementary-semi-deciders.md)

## Expansion

Lemma 35 supplies the reduction from positive stable reachability to failure of the decider property, with immediate observation preserved. Its sink rules allow any configuration of length at least two containing a bottom-opinion agent to reach the all-sink consensus. The one-agent cases are handled separately: an original top-opinion initial state witnesses nonemptiness immediately, while in the other branch each new one-agent input is bottom-stable.

For the successor case, the one-step handshake simulation and the combination of complementary semi-deciders are separate prerequisites. The full effective translation from a linear-bounded nondeterministic Turing machine to an immediate-observation successor protocol with the same language on nonempty words remains to be established (Section 6.1, Lemmas 32–33, Corollary 34 and Appendix A.8). This includes projecting and cleaning up partial handshakes and proving preservation of semi-decision; simulating the machine with resets and rejecting invalid tape encodings; restricting to initial tape configurations, projecting to input letters and handling one-letter inputs; and using closure of nondeterministic linear space under complement to obtain a decider. The remaining reduction uses that translation to transfer undecidable machine emptiness to immediate-observation successor protocols, hence to unrestricted successor protocols, and then applies Lemma 35 (Corollary 36).

For the order-only case, the reduction from Post correspondence to protocol emptiness remains to be represented (Theorem 37 and Appendix A.9). It uses a format check for a delimited pair of words and two homomorphism checks whose reading heads verify the same proposed image. Their product must reach a positive stable consensus exactly when the Post correspondence instance has a solution; Lemma 35 then transfers this undecidability to the decider property.

## Sources

- Michael Blondin, Michaël Cadilhac, Benjamin Courchesne, Lucie Guillou, Corto Mascle and Isa Vialard, "Population Protocols over Ordered Agents", in *53rd International Colloquium on Automata, Languages, and Programming (ICALP 2026)*, Leibniz International Proceedings in Informatics 374, Schloss Dagstuhl, 2026, article 167, doi:[10.4230/LIPIcs.ICALP.2026.167](https://doi.org/10.4230/LIPIcs.ICALP.2026.167); read in arXiv:2605.09937v1 ([arXiv](https://arxiv.org/abs/2605.09937v1)), cited by section: Section 2 (population protocols over ordered agents, consensus, stability, fairness, deciders), Section 6 (the simulation of linear-space machines by $\mathrm{IOPP}[+1]$), and Section 7 with Appendix A.9 (the reduction from emptiness of Lemma 35 and its full proof, the corollary for $\mathrm{IOPP}[+1]$ and $\mathrm{PP}[+1]$, the theorem for $\mathrm{PP}[<]$, and the conditional decidability for $\mathrm{IOPP}[<]$).
