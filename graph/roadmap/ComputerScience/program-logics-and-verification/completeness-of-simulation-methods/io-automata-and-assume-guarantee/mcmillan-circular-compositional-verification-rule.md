# McMillan circular compositional verification rule

McMillan's circular compositional rule proves that a synchronous machine $Q$ refines a specification machine $P$ by verifying each signal's specification component $P_\sigma$ against a mixed environment machine $E_\sigma$ combining components of $P$ and $Q$, provided the zero-delay combinational dependency graph is acyclic.

Let $S$ be a finite set of signals and $V$ a finite set of values. An *execution* assigns to every signal a sequence of values $\mathbb{N} \to V$. A *machine* is a conjunction $M = \bigwedge_{\sigma \in S} M_\sigma$ of *components*, each either a *gate* $\bigvee_{j=1}^{m} \bigl(\sigma(t) = f_j(\tau_1(t), \dots, \tau_k(t))\bigr)$ or a *latch* $\bigvee_{j=1}^{m} \bigl(\sigma(t+1) = f_j(\tau_1(t), \dots, \tau_k(t))\bigr) \land \bigvee_{j=1}^{m'} \bigl(\sigma(0) = v_j\bigr)$, where $m, m' \ge 1$, each $f_j : V^k \to V$ and each $v_j \in V$; the disjunctions let a component leave its output only partly specified. A machine is identified with its set of executions. Let $Q = \bigwedge_{\sigma \in S} Q_\sigma$ (the implementation machine) and $P = \bigwedge_{\sigma \in S} P_\sigma$ (the specification machine). The *zero-delay dependency graph* on $S$ has an edge $\tau \to \sigma$ whenever $P_\sigma$ or $Q_\sigma$ is a gate with input $\tau$.

For each signal $\sigma \in S$, let $E_\sigma$ be a mixed environment machine of the form

$$
E_\sigma = Q_\sigma \land \bigwedge_{\tau \in S \setminus \{\sigma\}} R_{\sigma, \tau}, \qquad R_{\sigma, \tau} \in \{P_\tau, Q_\tau\},
$$

so $E_\sigma$ retains $Q$'s own component for $\sigma$ and may substitute specification components $P_\tau$ for other signals (even with circular mutual assumptions across distinct signals).

**Theorem (McMillan, CAV 1997, Section 2, Theorem 1).** Assume that the zero-delay combinational dependency graph on $S$ is acyclic (there are no cycles of zero-delay gates). If for every signal $\sigma \in S$ every execution of $E_\sigma$ satisfies $P_\sigma$ (written $E_\sigma \Rightarrow P_\sigma$), then every execution of $Q$ satisfies $P$ (written $Q \Rightarrow P$).

**Proof idea.** Fix a topological order $\prec$ of the acyclic combinational dependency graph on $S$, and argue by induction on the lexicographic order on $\mathbb{N} \times S$ (time step $t$ first, then $\sigma$ under $\prec$). Given an execution of $Q$ that satisfies $P_\tau$ at all $(t', \tau) <_{\mathrm{lex}} (t, \sigma)$, modify the execution after $(t, \sigma)$ according to the components of $E_\sigma$ (which is possible because zero-delay dependencies are acyclic) to obtain an execution of $E_\sigma$ agreeing with the original execution at $(t, \sigma)$; the premise $E_\sigma \Rightarrow P_\sigma$ then establishes $P_\sigma$ at $(t, \sigma)$.

## Depends on

- [Automata and trace inclusion](../forward-and-backward-simulations/automata-and-trace-inclusion.md)

## Proof depends on

- [Automata and trace inclusion](../forward-and-backward-simulations/automata-and-trace-inclusion.md)

## Sources

- K. L. McMillan, "A compositional rule for hardware design refinement", *CAV 1997*, LNCS 1254, Springer, 1997, pp. 24–35, Section 2 (Theorem 1), <https://doi.org/10.1007/3-540-63166-6_6>
