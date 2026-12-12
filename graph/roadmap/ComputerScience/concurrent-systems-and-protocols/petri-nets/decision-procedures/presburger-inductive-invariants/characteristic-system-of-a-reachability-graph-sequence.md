# Characteristic system, large solution condition and loop conditions

Let $U = M_0 a_1 M_1 \cdots a_k M_k$ be a [marked reachability graph sequence](marked-reachability-graph-sequences.md) for a vector addition system $(\Sigma, n, \delta)$, with $M_j = (m_j, x_j, G_j, x_j', m_j')$ and $G_j = (Q_j, \Sigma, T_j)$, and write $\delta(t) = \delta(a)$ for a transition $t = (q, a, q')$.

- **Kirchhoff laws.** For states $q$ and $q'$ of a graph $G = (Q, \Sigma, T)$, a function $\mu : T \to \mathbb{Q}$ satisfies the Kirchhoff laws $\chi_{q,G,q'}(\mu)$ if every state $p$ satisfies

    $$\sum_{t = (p_0, a, p) \in T} \mu(t) + e(q, p) = \sum_{t = (p, a, p_1) \in T} \mu(t) + e(p, q'),$$

    where $e(u, v)$ is $1$ if $u = v$ and $0$ otherwise. The system $\chi_{q,G,q}$ does not depend on $q$ and is written $\chi_G$. The Parikh image $\|\pi\| : T \to \mathbb{N}$ of a path $\pi$ from $q$ to $q'$, which counts its transitions, satisfies $\chi_{q,G,q'}$.
- **Characteristic system.** Its unknowns are $(s_j, \mu_j, s_j')_{0 \le j \le k}$ with $s_j, s_j' \in \mathbb{Q}^n$ and $\mu_j : T_j \to \mathbb{Q}$. Its equations are $s_{j-1}' + \delta(a_j) = s_j$ for $1 \le j \le k$ and, for $0 \le j \le k$, $s_j + \sum_{t \in T_j} \mu_j(t) \delta(t) = s_j'$, $s_j[i] = m_j[i]$ whenever $m_j[i] \in \mathbb{N}$, $s_j'[i] = m_j'[i]$ whenever $m_j'[i] \in \mathbb{N}$, and $\chi_{x_j, G_j, x_j'}(\mu_j)$. The *homogeneous characteristic system*, in unknowns $(s_{0,j}, \mu_{0,j}, s_{0,j}')_j$, replaces the constant terms by $0$: $s_{0,j-1}' = s_{0,j}$, $s_{0,j} + \sum_{t \in T_j} \mu_{0,j}(t) \delta(t) = s_{0,j}'$, $s_{0,j}[i] = 0$ whenever $m_j[i] \in \mathbb{N}$, $s_{0,j}'[i] = 0$ whenever $m_j'[i] \in \mathbb{N}$, and $\chi_{G_j}(\mu_{0,j})$. Every accepted sequence $(s_j, \pi_j, s_j')_j$ gives the solution $(s_j, \|\pi_j\|, s_j')_j$; the solutions of this form are *concretizable*.
- **Large solution condition.** $U$ satisfies it if some nondecreasing sequence $(\xi_c)_{c \in \mathbb{N}}$ of solutions $\xi_c = (s_{j,c}, \mu_{j,c}, s_{j,c}')_j$ of the characteristic system with components in $\mathbb{N}$ has, for every $j$, $\lim_c s_{j,c} = m_j$, $\lim_c \mu_{j,c}(t) = \top$ for every $t \in T_j$, and $\lim_c s_{j,c}' = m_j'$.
- **Loop conditions.** A marked reachability graph $M = (m, x, G, x', m')$ satisfies the *input loop condition* if there are cycles $x \xrightarrow{w_c}_G x$ and a nondecreasing sequence $(m_c)_c$ of extended configurations with $m \xrightarrow{w_c} m_c$ for every $c$ and $\lim_c m_c = x$, and the *output loop condition* if there are cycles $x' \xrightarrow{w_c'}_G x'$ and a nondecreasing sequence $(m_c')_c$ of extended configurations with $m_c' \xrightarrow{w_c'} m'$ for every $c$ and $\lim_c m_c' = x'$.

Two misprints of the source are corrected here: it declares the function in the Kirchhoff laws as $\mu : Q \to \mathbb{Q}$, while its sums range over transitions, and its third limit in the large solution condition reads $\lim_c s_{j,c} = m_j'$, where its proof of Lemma 3.5 uses $s_{j,c}'$.

## Depends on

- [Marked reachability graph sequences](marked-reachability-graph-sequences.md)

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Section 3.2: the input and output loop conditions, p. 5, the Kirchhoff laws, p. 6, and the characteristic system, its homogeneous form (Figure 3) and the large solution condition, p. 7.
