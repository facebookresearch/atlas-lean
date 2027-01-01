# Hard instances for the episodic regret lower bound

These are the hard instances on which the episodic regret lower bound is proved. There are $\Theta(HSA)$ candidate
triples (stage, leaf, action) when $\bar H = \Theta(H)$, and they play the part of the arms of a multi-armed bandit.

Assume $S \ge 6$, $A \ge 2$, that $S = 3 + (A^d - 1)/(A - 1)$ for an integer $d$, and that $H \ge 3d$. Fix an integer
$\bar H$ with $1 \le \bar H \le H - d$ and a number $\varepsilon_0 \in [0, 1/2]$. The class $\mathcal C_{\bar H, \varepsilon_0}$
consists of [episodic MDPs](../episodic-mdp-with-stage-dependent-transitions.md) with $S$ states, the action set
$\mathcal A = \{1, \dots, A\}$, horizon $H$ and stage-dependent transition kernels $p_h$ (written $P_h$ on the
[linked page](../episodic-mdp-with-stage-dependent-transitions.md)), all sharing the following states,
initial state and rewards.

- **States.** A *waiting* state $s_w$, a *good* state $s_g$, a *bad* state $s_b$, and $S - 3$ states arranged as a
  full $A$-ary tree of depth $d - 1$ with root $s_{\mathrm{root}}$; its set of leaves is
  $\mathcal L = \{s_1, \dots, s_L\}$. Every episode starts in $s_w$.
- **Transitions in the tree.** They are deterministic: at every stage, action $a$ in an inner node leads to its
  $a$-th child.
- **Transitions from the waiting state.** For a fixed action $a_w$,
  $p_h(s_w \mid s_w, a) = \mathbf 1\{a = a_w,\ h \le \bar H\}$ and
  $p_h(s_{\mathrm{root}} \mid s_w, a) = 1 - p_h(s_w \mid s_w, a)$: the agent may wait in $s_w$ up to stage $\bar H$ and
  must then descend the tree.
- **Absorbing states.** $p_h(s_g \mid s_g, a) = p_h(s_b \mid s_b, a) = 1$ for every $h$ and $a$.
- **Rewards.** $r_h(s, a) = \mathbf 1\{s = s_g,\ h \ge \bar H + d + 1\}$, depending on the stage and state, but not on the
  action.
- **Transitions from the leaves.** For each triple $(h^*, \ell^*, a^*) \in \{1 + d, \dots, \bar H + d\} \times \mathcal L
  \times \mathcal A$, the instance $M_{(h^*, \ell^*, a^*)}$ has, for every leaf $s_i$, action $a$ and stage $h$,

    $$p_h(s_g \mid s_i, a) = \tfrac12 + \Delta(h, s_i, a), \qquad p_h(s_b \mid s_i, a) = \tfrac12 - \Delta(h, s_i, a),$$

  with $\Delta(h, s_i, a) = \varepsilon_0 \, \mathbf 1\{(h, s_i, a) = (h^*, \ell^*, a^*)\}$. The *reference instance*
  $M_0$ has $\Delta \equiv 0$.

Then $\mathcal C_{\bar H, \varepsilon_0} = \{M_0\} \cup \{M_{(h^*, \ell^*, a^*)} : (h^*, \ell^*, a^*) \in
\{1 + d, \dots, \bar H + d\} \times \mathcal L \times \mathcal A\}$. In
$M_{(h^*, \ell^*, a^*)}$ with $\varepsilon_0 > 0$ there is a single leaf $\ell^*$ where the action $a^*$ at stage $h^*$
increases the probability of arriving at $s_g$; for $\varepsilon_0 = 0$ all instances have the kernels of $M_0$.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../episodic-mdp-with-stage-dependent-transitions.md)

## Proof depends on

None.

## Sources

- O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, "Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited", *Proceedings of the 32nd International Conference on Algorithmic Learning Theory* (ALT 2021), PMLR 132, [PDF](https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf), Assumption 1 and Section 3.1, "Hard MDP instances", with Figure 2 (pp. 6–8 of the PMLR PDF).
