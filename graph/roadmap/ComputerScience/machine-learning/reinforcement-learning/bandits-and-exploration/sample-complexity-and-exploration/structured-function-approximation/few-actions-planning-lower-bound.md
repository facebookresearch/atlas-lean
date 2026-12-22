# Planning lower bound with few actions under linear realizability

Exponential query cost under linear realizability does not need exponentially many actions. With $A \ge d^{1/4} \wedge H^{1/2}$ actions and deterministic transitions, planning to accuracy $0.01$ needs $2^{\Omega(d^{1/4} \wedge H^{1/2})}$ queries, whether $v^\star$, $q^\star$, or both on reachable states are linear, even with global access.

**Classes.** For $B \ge 0$ and positive integers $d, H, A$, consider featurized fixed-horizon MDPs with finite state space, actions $[A]$, horizon $H$ (stages encoded in the states, with a final absorbing zero-reward state), random rewards in $[0,1]$ and total expected reward as the objective:

- $\mathcal{M}^{v^\star}_{B,d,H,A}$: a feature map $\varphi : \mathcal{S} \to \mathbb{R}^d$ with $\sup_s \lVert\varphi(s)\rVert_2 \le 1$ and some $\lVert\theta^\star\rVert_2 \le B$ with $v^\star(s) = \varphi(s)^{\mathsf T}\theta^\star$ for all $s$;
- $\mathcal{M}^{q^\star}_{B,d,H,A}$: $\varphi : \mathcal{S}\times[A] \to \mathbb{R}^d$ with $\lVert\varphi\rVert_2 \le 1$ and $q^\star(s,a) = \varphi(s,a)^{\mathsf T}\theta^\star$ for all $(s,a)$, $\lVert\theta^\star\rVert_2 \le B$;
- $\mathcal{M}^{v^\star/q^\star\,\mathrm{reach}}_{B,d,H,A}$: two feature maps of norm at most $1$ and one $\theta^\star$ with $\lVert\theta^\star\rVert_2 \le B$ realizing both $v^\star$ and $q^\star$ on every state reachable from the initial states.

$\mathcal{M}^{\mathrm{Pdet}}$ denotes the featurized MDPs with deterministic transitions (rewards may be random). A planner, called with the current state, queries a simulator and returns an action; it is $\delta$-sound for a class if, from every start state of every member, its total expected reward is within $\delta$ of optimal. Under *global access* the planner knows all states and features in advance and may query any state. Its query cost is the worst-case expected number of queries in a call, and $C^\star_{\mathrm{GA}}(\mathcal{M},\delta)$ is the minimax query cost over $\delta$-sound planners.

**Theorem.** For $B \ge 315$, $d \ge 31$, $H \ge 81$, $A \ge d^{1/4} \wedge H^{1/2}$, every $0 < \delta \le 0.01$, and $\mathcal{M}$ any of the three classes above,

$$
C^\star_{\mathrm{GA}}\big(\mathcal{M} \cap \mathcal{M}^{\mathrm{Pdet}}, \delta\big) = 2^{\Omega(d^{1/4} \wedge H^{1/2})}.
$$

Since global access is easier than local access, the same lower bound holds for planners with local access only.

**Scope.** The bound is information-theoretic and holds against planners with unbounded computation. For a fixed number of actions it is complemented by the source's local-access upper bound $\mathrm{poly}((dH/\delta)^A, B)$ for $\mathcal{M}^{v^\star}$, for $\mathcal{M}^{v^\star/q^\star\,\mathrm{reach}}$, and for $\mathcal{M}^{q^\star} \cap \mathcal{M}^{\mathrm{Pdet}}$. The source contrasts this with a polynomial upper bound of Du et al. (2021) when $v^\star$ and $q^\star$ are both realizable at all states, not just reachable ones.

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on


- [Payoff for a sequence of hypercube guesses](hypercube-guessing-payoff.md)
- [Geometric bounds for the hypercube guessing payoff](hypercube-guessing-payoff-bounds.md)

## Expansion

The payoff definition specifies the allowed secrets, the minimum Hamming separation between successive corners, and the multiplicative penalty. Lemma 4.2 bounds the empty-sequence benchmark and gives the exponential bound $(25/32)^{K+1}$ on the payoff of a length-$K$ sequence whose last corner is not close to the secret. The full abstract game and Theorem 4.1 still require the oracle feedback rules, including the Bernoulli draw with this payoff as its mean in the full-length non-hit case, the rule that scores the final submission at its first close guess or at its last guess if none is close, and the soundness criterion. The lower-bound proof must control both the chance of guessing near the hidden corner and the chance of seeing nonzero Bernoulli feedback, then derive a worst-case expected cost of $2^{\Omega(\min(p,K))}$.

The MDP construction uses Eq. (21) to choose $A=p$, with $p$ of order $\min(H^{1/2},d^{1/4})$ and $K$ of order $H/p$. Its expansion must give the deterministic round dynamics, including which repeated actions terminate play and which freeze the corner, and explain why duplicating actions covers larger action sets. Lemma 4.6 still requires a page showing how to reproduce the reward and next state at an arbitrary queried state-action pair with at most one game query, including for states unreachable from the initial state.

The realizability argument still requires the greedy policy and its optimality proof, the degree-at-most-four expression in the secret, and the construction and norm bounds for the feature maps and parameter. Lemmas 4.14–4.16 must account separately for state values on all states, action values on all state-action pairs, and both on reachable states with a common parameter. The all-state variants must also account for the rewards at unreachable states.

Section 4.8 still requires the soundness transfer: turn the first eight rounds of the MDP run into an admissible final submission, show that its expected payoff preserves $0.01$-soundness, and charge at most $8p\bar N+8p$ game queries in expectation when the MDP planner's per-call cost is $\bar N$. Combining this budget with Theorem 4.1 and the parameter scales gives the stated exponent. The accuracy convention is governed by the proof at tolerance $0.01$: any planner sound at a smaller positive tolerance is also sound at $0.01$. Theorem 1.1's large-tolerance wording cannot be literal, since $\delta\ge H$ makes every planner sound with zero queries; Theorem 2.1 uses a small positive tolerance for the companion bound. The parameter thresholds $B\ge315$, $d\ge31$, and $H\ge81$ come from the construction and reduction.

## Sources

- G. Weisz, Cs. Szepesvári and A. György, "TensorPlan and the Few Actions Lower Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions", Algorithmic Learning Theory (ALT 2022), PMLR 167:1097–1137. Numbers from arXiv:2110.02195v2: Section 1 (classes, soundness, query cost), Theorem 1.1, Theorem 1.2, Eq. (1), Theorem 2.1, Assumption 3.1, Theorem 4.1, Lemmas 4.6 and 4.14–4.16, Section 4.8 (proof of Theorem 1.1). <https://arxiv.org/abs/2110.02195v2>
