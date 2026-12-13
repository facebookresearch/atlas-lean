# Marked reachability graph sequences

Let $\mathcal{V} = (\Sigma, n, \delta)$ be a [vector addition system](labelled-vector-addition-systems.md). A *graph* $G = (Q, \Sigma, T)$ has a finite set $Q$ of states and a finite set $T \subseteq Q \times \Sigma \times Q$ of transitions. A *path* labelled $a_1 \cdots a_k$ from $q_0$ to $q_k$ is a word $t_1 \cdots t_k$ of transitions with $t_j = (q_{j-1}, a_j, q_j)$, written $q_0 \xrightarrow{a_1 \cdots a_k}_G q_k$; it is a *cycle* if $q_0 = q_k$, and $|\pi|_t$ is the number of occurrences of a transition $t$ in a path $\pi$. The graph is *strongly connected* if every state has a path to every state. A *reachability graph* for $\mathcal{V}$ is a graph whose states are extended configurations and whose transitions $(q, a, q')$ all satisfy $q \xrightarrow{a} q'$.

A *marked reachability graph* $M = (m, x, G, x', m')$ is a strongly connected reachability graph $G$ with an *input state* $x$ and an *output state* $x'$ among its states, and extended configurations $m \preceq x$ and $m' \preceq x'$, its *input constraint* and *output constraint*. An *accepted tuple* for $M$ is a tuple $(s, \pi, s')$ of a path $\pi$ of $G$ from $x$ to $x'$, labelled $\sigma$, and configurations $s \preceq m$ and $s' \preceq m'$ with $s \xrightarrow{\sigma} s'$.

A *marked reachability graph sequence* for $(m, \mathcal{V}, m')$ is a sequence $U = M_0 a_1 M_1 \cdots a_k M_k$ of actions $a_j$ and marked reachability graphs $M_j = (m_j, x_j, G_j, x_j', m_j')$, with $G_j = (Q_j, \Sigma, T_j)$, such that $m_0 \preceq m$ and $m_k' \preceq m'$. An *accepted sequence* for $U$ is a sequence $(s_j, \pi_j, s_j')_{0 \le j \le k}$ of accepted tuples $(s_j, \pi_j, s_j')$ for $M_j$ with $s_{j-1}' \xrightarrow{a_j} s_j$ for $1 \le j \le k$. The *language* $L(U)$ is the set of words $\sigma_0 a_1 \sigma_1 \cdots a_k \sigma_k$ such that some accepted sequence has each $\pi_j$ labelled $\sigma_j$; it is contained in $L(m, \mathcal{V}, m')$.

The sequence $U$ is *perfect* if for every $c \in \mathbb{N}$ some accepted sequence $(s_j, \pi_j, s_j')_{0 \le j \le k}$ satisfies, for every $j$:

- $s_j[i] \ge c$ for every $i$ with $m_j[i] = \top$;
- some prefix $x_j \xrightarrow{w_j}_{G_j} x_j$ of $\pi_j$ and some configuration $r_j$ satisfy $s_j \xrightarrow{w_j} r_j$ and $r_j[i] \ge c$ for every $i$ with $x_j[i] = \top$;
- $|\pi_j|_t \ge c$ for every $t \in T_j$;
- some suffix $x_j' \xrightarrow{w_j'}_{G_j} x_j'$ of $\pi_j$ and some configuration $r_j'$ satisfy $r_j' \xrightarrow{w_j'} s_j'$ and $r_j'[i] \ge c$ for every $i$ with $x_j'[i] = \top$;
- $s_j'[i] \ge c$ for every $i$ with $m_j'[i] = \top$.

## Depends on

- [Vector addition systems with labelled actions](labelled-vector-addition-systems.md)

## Proof depends on

None.

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Section 2, the paragraph on graphs, pp. 3–4, and Section 3.1: reachability graphs, marked reachability graphs, accepted tuples, marked reachability graph sequences, accepted sequences, their languages and Definition 3.2 (perfect sequences), pp. 4–5.
