# Session type encoding finite queue-machine control

Let $M=(Q,\Sigma,\Gamma,\#,s,\delta)$ be a queue machine. Take one recursion variable $t_q$ for each state $q$. For $q\in Q$ and a set $V\subseteq Q$ of states already visited on the current branch, define the control type $E(q,V)$ as follows.

- If $q\in V$, put $E(q,V)=t_q$.
- Otherwise, for each $A\in\Gamma$ write $\delta(q,A)=(q_A,w_A)$. Bind $t_q$ and branch on the symbol read:

    $$
    E(q,V)=\mu t_q.\,\&\{A:O(w_A,E(q_A,V\cup\{q\}))\}_{A\in\Gamma}.
    $$

Here $O(w,U)$ prefixes the continuation $U$ with one singleton output for each symbol of $w$, in order: $O(\varepsilon,U)=U$ and $O(Bv,U)=\oplus\{B:O(v,U)\}$. In particular, a transition that enqueues nothing has no output prefix. The initial control type is $E(s,\varnothing)$.

## Depends on

- [Deterministic queue machine](queue-machine.md)
- [Binary session syntax and asynchronous subtyping](../asynchronous-subtyping-of-binary-session-types.md)

## Proof depends on

None.

## Sources

- Bravetti, Carbone and Zavattaro, [“Undecidability of asynchronous session subtyping”](https://doi.org/10.1016/j.ic.2017.07.010), *Information and Computation* 256 (2017), 300–320, Definition 3.8 and Figure 3 ([arXiv:1611.05026v3, pp. 13–14](https://arxiv.org/pdf/1611.05026v3#page=13)).
