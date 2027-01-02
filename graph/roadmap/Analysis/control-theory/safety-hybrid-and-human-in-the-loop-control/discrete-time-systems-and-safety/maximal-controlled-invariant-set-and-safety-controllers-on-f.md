# Maximal controlled invariant set and safety controllers on finite systems

For a finite nondeterministic control system, the largest controlled invariant subset of the safe set
is exactly the set of states from which a controller can guarantee safety.

1. **Model and controllable predecessor.** A finite system is $(X, U, \mathrm{Post})$ with finite state
   and input sets $X$ and $U$ and a successor map $\mathrm{Post} : X \times U \to 2^X$.
   An input $u$ is enabled at $x$ when $\mathrm{Post}(x,u) \ne \emptyset$. The controller chooses an
   enabled input and the environment chooses a successor. A play ends only at a deadlock, a state with
   no enabled input. Safety for $S \subseteq X$ requires every play to be infinite and to stay in $S$.
   Thus even a deadlock in $S$ is losing. If every state has an enabled input, all plays are infinite.
   For $Y \subseteq X$, $\mathrm{CPre}(Y) = \{x : \exists u \text{ enabled at } x,\ \mathrm{Post}(x,u)
   \subseteq Y\}$; deadlocks are never in $\mathrm{CPre}(Y)$.
2. **Maximal controlled invariant subset.** A set $Y \subseteq S$ is controlled invariant if
   $Y \subseteq \mathrm{CPre}(Y)$. The largest such set is the greatest fixed point $W$ of
   $Y \mapsto S \cap \mathrm{CPre}(Y)$. The decreasing sequence $Y_0 = S$,
   $Y_{i+1} = S \cap \mathrm{CPre}(Y_i)$ reaches $W$ after at most $\lvert S \rvert$ strict decreases.
   For example, if $S = \{x\}$ and $x$ is a deadlock, then $W = \emptyset$.
3. **Safety controller.** A memoryless controller that chooses, at each $x \in W$, an enabled $u$ with
   $\mathrm{Post}(x,u) \subseteq W$ makes every play from an initial state in $W$ infinite and keeps it inside $S$;
   from any initial state outside $W$, no controller, with or without memory, does so.
4. **Game reading.** In the turn-based game, the controller moves from $x$ to $(x,u)$ for an enabled
   $u$, and the environment moves from $(x,u)$ to a state in $\mathrm{Post}(x,u)$. A deadlock has just
   one move, to an absorbing sink $\bot$. The controller must avoid $(X \setminus S) \cup \{\bot\}$.
   Among positions in $X \cup \{\bot\}$, the controller's winning region is $W$ and the environment's
   attractor of the forbidden set is $(X \setminus W) \cup \{\bot\}$. Both players have memoryless
   winning strategies on their respective winning regions. The reachability and safety
   duality of the cited source is stated for game graphs in which every state has a successor, which the sink
   provides.

## Expansion

- The controllable predecessor for finite systems with losing deadlocks.
- The greatest controlled invariant subset of $S$ and the $|S|$ bound on strict decreases.
- Memoryless safety controllers on $W$ and impossibility of safety outside $W$ even with memory.
- The correspondence between system states and winning regions in the safety game with a sink.

## Depends on

- [Discrete-time dynamical system (input-driven state-update map)](discrete-time-dynamical-system.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Greatest fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)
- [Arenas, strategies and memory structures](../../../../TheoryOfComputation/omega-automata-and-games/muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)
- [Controllable predecessor](../../../../TheoryOfComputation/omega-automata-and-games/parity-games/cpre.md)
- [Attractor](../../../../TheoryOfComputation/omega-automata-and-games/parity-games/attractor.md)

## Proof depends on

- [Indexing a finite type by its cardinal](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/indexing-a-finite-type-by-its-cardinal/indexing-a-finite-type-by-its-cardinal.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)
- [Finite iteration computes the greatest fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-gfp-fin-iff-gfp.md)
- [Characterization of the attractor](../../../../TheoryOfComputation/omega-automata-and-games/parity-games/mem-attractor-iff.md)
- [Reachability and safety games are positionally determined and solvable in linear time](../../../../TheoryOfComputation/omega-automata-and-games/muller-rabin-and-streett-games/reachability-and-safety-games.md)

## Sources

- The finite-system results in items 2–3 and the state-space correspondence in item 4 are derived here
  under the convention in item 1 that deadlocks are losing.
- B. Jobstmann, *Reachability and Büchi games*, lecture slides, Bucharest, May 2010: reachability games
  via attractors with memoryless winning strategies, game graphs in which every state has a successor,
  and safety games as the dual of reachability games. <http://www-verimag.imag.fr/~iosif/LAT/w2_wed_3.pdf>
