# Preemptive and post-posed safety shields for reinforcement learning

A safety shield synthesized from the winning region of a finite-state safety game constrains a learned policy either preemptively (masking unsafe actions before selection) or post-posedly (overriding only unsafe proposed actions).

Let $\mathcal{G} = (Q, A, \Delta, F_{\mathrm{safe}})$ be a finite turn-based two-player safety game with nondeterministic environment transitions representing an abstract environment and safety monitor automaton, where $Q$ is the finite product state space, $A$ is the finite action set, $\Delta : Q \times A \to \mathcal{P}(Q) \setminus \{\emptyset\}$ gives the nondeterministic environment successors, and $F_{\mathrm{safe}} \subseteq Q$ is the safe set. Let $W \subseteq F_{\mathrm{safe}}$ be the **maximal winning (controlled invariant) region** of the safety game, and for each $q \in W$ let $A_{\mathrm{safe}}(q) = \{a \in A : \Delta(q, a) \subseteq W\} \ne \emptyset$ be the set of safe actions.

Given a learned policy $\pi_\theta$:

1. **Preemptive shield.** At state $q \in W$, the shield restricts the policy's action choices to the nonempty subset $A_{\mathrm{safe}}(q)$ before $\pi_\theta$ selects an action $a \in A_{\mathrm{safe}}(q)$.

2. **Post-posed shield.** At state $q \in W$, $\pi_\theta$ proposes an action $a_1 \in A$; the shield outputs $a_1$ unchanged whenever $a_1 \in A_{\mathrm{safe}}(q)$, and otherwise overrides it with a designated safe fallback action $a_{\mathrm{fb}}(q) \in A_{\mathrm{safe}}(q)$.

## Depends on

- [Maximal controlled invariant set and safety controllers on finite systems](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/maximal-controlled-invariant-set-and-safety-controllers-on-f.md)
- [Runtime safety shield (simplex) over discrete dynamics](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/runtime-safety-shield-over-discrete-dynamics.md)

## Proof depends on

- [Maximal controlled invariant set and safety controllers on finite systems](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/maximal-controlled-invariant-set-and-safety-controllers-on-f.md)
- [Runtime safety shield (simplex) over discrete dynamics](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/runtime-safety-shield-over-discrete-dynamics.md)

## Sources

- M. Alshiekh, R. Bloem, R. Ehlers, B. Könighofer, S. Niekum, and U. Topcu, *Safe reinforcement learning via shielding*, Proceedings of the AAAI Conference on Artificial Intelligence 32(1) (2018), 2669–2678, Section 3. <https://doi.org/10.1609/aaai.v32i1.11797>
