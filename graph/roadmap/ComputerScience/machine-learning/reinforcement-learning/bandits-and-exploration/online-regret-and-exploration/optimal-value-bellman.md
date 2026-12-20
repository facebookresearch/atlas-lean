# Bellman optimality recursion and greedy optimal policies in a tabular episodic MDP

Let $M$ be an episodic Markov decision process on a finite set of states $\mathcal{S}$ and a finite
set of actions $\mathcal{A}$ with horizon $H$, whose stages $h = 0, \dots, H - 1$ have rewards
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition probabilities
$P_h(\cdot \mid x, a)$. Write $V_h^\pi$ ($h \le H$) and $Q_h^\pi$ ($h < H$) for the value and the
action value of a deterministic Markov policy $\pi = (\pi_0, \dots, \pi_{H-1})$, and
$V_h^\star(x) = \sup_\pi V_h^\pi(x)$ and $Q_h^\star(x, a) = \sup_\pi Q_h^\pi(x, a)$ for the optimal
value and the optimal action value, suprema over the finitely many such policies ($V_h^\star(x)$
is $0$ when there is no policy). Then:

1. $V_H^\star(x) = 0$ for every $x$;
2. $Q_h^\star = r_h + P_h V_{h+1}^\star$, that is,
   $Q_h^\star(x, a) = r_h(x, a) + \sum_y P_h(y \mid x, a) V_{h+1}^\star(y)$ for all $h < H$, $x$
   and $a$;
3. $V_h^\star(x) = \max_{a \in \mathcal{A}} Q_h^\star(x, a)$ for all $h < H$ and $x$, the maximum
   written as the supremum over the finite set $\mathcal{A}$; with no action, both sides are $0$,
   by the convention that an empty supremum of real numbers is $0$;
4. every policy $\pi$ greedy for $Q^\star$ at every stage, that is, with
   $Q_h^\star(x, a) \le Q_h^\star(x, \pi_h(x))$ for all $h < H$, $x$ and $a$, attains the optimal
   value at every stage and state: $V_h^\pi(x) = V_h^\star(x)$ for all $h \le H$ and $x$.

Stages are numbered from $0$. With the stages numbered $1, \dots, H$, part 1 reads
$V_{H+1}^\star \equiv 0$, and parts 2 and 3 are the recursion for $h = H, H - 1, \dots, 1$.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, Section 2, Eq. (2.1), for parts 1 to 3, with the stages numbered $1, \dots, H$ and $Q_h^\star$ defined as $r_h + P_h V_{h+1}^\star$. It states that some policy attains $V_h^\star(x)$ for every $x$ and $h$, as do M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, ICML 2017, PMLR 70, Section 2, for one transition distribution; neither states that a greedy policy does (part 4).
