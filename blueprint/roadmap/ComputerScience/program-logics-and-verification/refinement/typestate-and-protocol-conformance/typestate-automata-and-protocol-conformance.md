# Typestate automata and protocol conformance

A typestate specification refines an object's static type with a deterministic finite-state protocol automaton whose transitions restrict legal operation sequences and designate an absorbing error state and valid finalization states.

Let $\Sigma_{\mathrm{op}}$ be a finite nonempty set of operations (methods) on a resource or object class. A *typestate automaton* is a deterministic finite-state automaton

$$
T = (Q, q_0, \Sigma_{\mathrm{op}}, \delta, Q_{\mathrm{acc}}, q_{\mathrm{err}})
$$

consisting of a finite set of typestates $Q$, an initial typestate $q_0 \in Q \setminus \{q_{\mathrm{err}}\}$, a total transition function $\delta : Q \times \Sigma_{\mathrm{op}} \to Q$, an absorbing error state $q_{\mathrm{err}} \in Q$ satisfying $\delta(q_{\mathrm{err}}, m) = q_{\mathrm{err}}$ for all $m \in \Sigma_{\mathrm{op}}$, and a set of accepting (properly finalized) states $Q_{\mathrm{acc}} \subseteq Q \setminus \{q_{\mathrm{err}}\}$.

Extend $\delta$ inductively to $\delta^* : Q \times \Sigma_{\mathrm{op}}^* \to Q$. Consider a concrete execution trace $\tau$ of an imperative program that allocates dynamic resource instances $o \in O(\tau)$ and records the finite (or infinite) sequence $w_\tau(o) \in \Sigma_{\mathrm{op}}^* \cup \Sigma_{\mathrm{op}}^\omega$ of operations invoked on $o$:

1. **Safety protocol conformance:** $\tau$ is *safety-conformant* to $T$ if for every allocated instance $o \in O(\tau)$ and every finite prefix $u$ of $w_\tau(o)$, $\delta^*(q_0, u) \neq q_{\mathrm{err}}$.
2. **Finalization protocol conformance:** a terminating trace $\tau$ is *fully conformant* to $T$ if it is safety-conformant and for every $o \in O(\tau)$, $\delta^*(q_0, w_\tau(o)) \in Q_{\mathrm{acc}}$ (for example, every opened file handle is closed before exit).

Viewed over the operation alphabet, safety conformance is equivalent to inclusion of each instance's finite operation traces in the safe language of $T$, connecting typestate contracts to [automata trace inclusion](../../completeness-of-simulation-methods/forward-and-backward-simulations/automata-and-trace-inclusion.md) and [behavioural subtyping](../behavioural-subtyping-preserves-client.md).

## Depends on

- [Automata and trace inclusion](../../completeness-of-simulation-methods/forward-and-backward-simulations/automata-and-trace-inclusion.md)
- [Behavioural subtyping preserves client correctness](../behavioural-subtyping-preserves-client.md)

## Proof depends on

- [Automata and trace inclusion](../../completeness-of-simulation-methods/forward-and-backward-simulations/automata-and-trace-inclusion.md)

## Sources

- R. E. Strom and S. Yemini, "Typestate: A programming language concept for enhancing software reliability", *IEEE Transactions on Software Engineering* SE-12(1):157–171, 1986, Sections II–III, <https://doi.org/10.1109/TSE.1986.6312929>
- R. DeLine and M. Fähndrich, "Typestates for objects", *ECOOP 2004*, LNCS 3086, Springer, 2004, pp. 465–490, Section 2, <https://doi.org/10.1007/978-3-540-24851-4_21>
