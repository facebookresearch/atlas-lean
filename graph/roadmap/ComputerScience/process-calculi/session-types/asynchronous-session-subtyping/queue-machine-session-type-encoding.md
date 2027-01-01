# Queue-machine session-type encoding

Let $M=(Q,\Sigma,\Gamma,\#,s,\delta)$ be a machine as in [Queue-machine acceptance](queue-machine-acceptance.md). Use the binary session-type syntax of [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md), with the queue alphabet $\Gamma$ as the label set. For a label $a\in\Gamma$ and a continuation type $R$, write $I_a(R)=\&\{a:R\}$ and $O_a(R)=\oplus\{a:R\}$. For a finite word $w=a_1\cdots a_m$ over $\Gamma$, write $I_w(R)$ and $O_w(R)$ for the corresponding nested prefixes in word order, with $a_1$ outermost. Both prefixes leave $R$ unchanged for the empty word $\varepsilon$.

Choose a recursion variable $t$. Define the queue type for content $w\in\Gamma^*$ by

$$
Z=\mu t.\,\oplus\{a:I_a(t)\}_{a\in\Gamma},\qquad U(w)=I_w(Z).
$$

In particular $U(\varepsilon)=Z$. A pending symbol contributes one singleton input, while the tail has one output alternative for each queue symbol.

For the control type, choose pairwise distinct recursion variables $t_q$ for $q\in Q$, distinct from $t$. For a current state $q\in Q$ and a set $V\subseteq Q$ of states already bound along the current nesting path, define

$$
E(q,V)=
\begin{cases}
t_q,&q\in V,\\
\mu t_q.\,\&\{a:O_{v_a}(E(r_a,V\cup\{q\}))\}_{a\in\Gamma},&q\notin V,
\end{cases}
$$

where $\delta(q,a)=(r_a,v_a)$ for each $a\in\Gamma$. Recursion in this definition terminates because every recursive call from the second case increases $V$. An empty append word contributes no output prefix. Starting with $V=\varnothing$, every reference to an already visited state is bound by its enclosing recursion binder. For input $x\in\Sigma^*$, the control type is $E(s,\varnothing)$ and the initial queue type is $U(x\#)$.

## Depends on

- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)
- [Queue-machine acceptance](queue-machine-acceptance.md)

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, “Undecidability of asynchronous session subtyping,” *Information and Computation* 256 (2017), 300–320, <https://doi.org/10.1016/j.ic.2017.07.010>. [Open version, arXiv:1611.05026v3](https://arxiv.org/pdf/1611.05026v3), §3.3, Definitions 3.7 and 3.8 (pp. 12–14).
