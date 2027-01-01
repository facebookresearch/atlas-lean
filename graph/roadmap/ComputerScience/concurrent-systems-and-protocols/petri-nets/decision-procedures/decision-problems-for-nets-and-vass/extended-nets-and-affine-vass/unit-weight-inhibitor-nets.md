# Unit-weight inhibitor nets

**Definition (Rosa-Velardo and de Frutos-Escrig, Section 4).** A unit-weight inhibitor net consists of disjoint finite sets $P$ of places and $T$ of transitions, a set $F \subseteq (P \times T) \cup (T \times P)$ of ordinary arcs, and a set $I \subseteq P \times T$ of inhibitor arcs. A marking is a function $M : P \to \mathbb{N}$, where $M(p)$ is the number of tokens at $p$ and $\mathbb{N}$ includes zero.

For a transition $t \in T$, let $A_t = \{p \in P : (p,t) \in F\}$ be its ordinary input places, $B_t = \{p \in P : (t,p) \in F\}$ its ordinary output places, and $Z_t = \{p \in P : (p,t) \in I\}$ the places it tests for emptiness. The transition is enabled at $M$ exactly when $M(p) \ge 1$ for all $p \in A_t$ and $M(p) = 0$ for all $p \in Z_t$. Firing an enabled transition produces the marking $M'$ given by

$$
M'(p) = M(p) - \mathbf{1}_{A_t}(p) + \mathbf{1}_{B_t}(p) \quad (p \in P),
$$

where $\mathbf{1}_S(p)$ is $1$ if $p \in S$ and $0$ otherwise. Inhibitor arcs affect enabling but do not themselves add or remove tokens. The number of inhibitor arcs is $|I|$: it counts place–transition pairs across the whole net.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)

## Sources

- Fernando Rosa-Velardo and David de Frutos-Escrig, “Decidability and complexity of Petri nets with unordered data”, *Theoretical Computer Science* 412(34):4439–4451, 2011, doi:10.1016/j.tcs.2011.05.007; authors’ open-access copy at <https://antares.sip.ucm.es/frosa/docs/TCS11.pdf>, Section 2, p. 5 (“Petri Nets”), and Section 4, p. 8 (the inhibitor-net definition immediately before Proposition 1).
