# n-firm Cournot game with general demand

The Cournot game models firms that simultaneously choose outputs of a homogeneous good, the market price being given by an inverse demand function of total output. Its pure Nash equilibria are the Cournot equilibria of oligopoly theory.

**Setting.** Fix an integer $n\ge 1$ of firms $i\in\{1,\dots,n\}$, a nonincreasing inverse demand function $P:[0,\infty)\to[0,\infty)$, and cost functions $C_i:[0,\infty)\to[0,\infty)$. No continuity, differentiability or concavity is assumed here; each theorem states its own regularity. A capacity version restricts firm $i$ to $q_i\in[0,L_i]$ with $L_i>0$.

**Definition (Cournot game).** Firm $i$ chooses $q_i\ge 0$ and receives

$$
\pi_i(q_1,\dots,q_n)=q_i\,P(Q)-C_i(q_i),\qquad Q=\sum_{j=1}^{n}q_j .
$$

Write $Q_{-i}=Q-q_i$ for the rivals' aggregate output. A *Cournot equilibrium* is a profile $q^*$ with $\pi_i(q^*)\ge\pi_i(q_i,q^*_{-i})$ for every firm $i$ and every feasible $q_i$. The best-response correspondence of firm $i$ is

$$
r_i(Q_{-i})=\arg\max_{q\in X_i}\big[q\,P(q+Q_{-i})-C_i(q)\big],\qquad X_i=[0,\infty)\text{ or }[0,L_i]\text{ in the capacity version}.
$$

The game is *symmetric* when costs and feasible output sets are identical across firms. Producing nothing yields $-C_i(0)$. A cost paid regardless of output can be represented by a constant added to $C_i$; an avoidable fixed production cost $F_i$ can instead be represented by $F_i\mathbf 1_{\{q>0\}}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vives (1999), Oligopoly Pricing: Old Ideas and New Tools, MIT Press.
- [Novshek (1985), On the Existence of Cournot Equilibrium, Review of Economic Studies 52](https://doi.org/10.2307/2297471)
- [Szidarovszky and Yakowitz (1977), A New Proof of the Existence and Uniqueness of the Cournot Equilibrium, International Economic Review 18](https://doi.org/10.2307/2525963)
