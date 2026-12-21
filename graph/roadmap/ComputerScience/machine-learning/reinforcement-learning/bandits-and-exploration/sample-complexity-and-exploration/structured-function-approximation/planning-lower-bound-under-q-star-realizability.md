# Planning lower bound under linear realizability of the optimal action values

Knowing features that make $q^\star$ exactly linear does not make planning with a generative model query-efficient. Any planner that is $9/128$-sound on all $q^\star$-realizable $H$-horizon problems with $d$-dimensional features needs $\min(e^{\Omega(d)}, \Omega(2^H))$ queries in the worst case.

**Problem class.** An MDP $M = (\mathcal{S}, \mathcal{A}, Q)$ has a finite action set and kernels $Q_a(\cdot \mid s)$ giving a reward and a next state; $\mathcal{S}_h$ is the set of states reachable from the fixed initial state $s_1$ in $h-1$ steps. A feature map $\varphi = (\varphi_h)_{h\in[H]}$, $\varphi_h : \mathcal{S}\times\mathcal{A} \to \mathbb{R}^d$, may depend on the stage. The pair $(M,\varphi)$ is *$q^\star$-realizable* if there is $\theta^\star \in \mathbb{R}^d$ with

$$
q^\star_h(s,a) = \langle \varphi_h(s,a), \theta^\star \rangle \qquad \text{for all } h \in [H],\ (s,a) \in \mathcal{S}_h \times \mathcal{A}.
$$

$\mathcal{M}_{H,d}$ is the set of such pairs with horizon $H$, dimension $d$ and rewards in $[0,1]$ almost surely. No bound on $\lVert\varphi\rVert$ or $\lVert\theta^\star\rVert$ is imposed, and only $q^\star$ (not the transitions, nor other policies' values) is assumed linear.

**Planners.** A local planner receives a stage $h$, a state $s_{\mathrm{in}} \in \mathcal{S}_h$, the state sets, the actions and the feature map. It sends queries $(s,a)$ to a simulator returning $(R, S') \sim Q_a(\cdot \mid s)$, may randomize, stops after $N < \infty$ queries almost surely, and outputs an action. Called along a trajectory, it implements a memoryless policy $\pi$. It is *$\delta$-sound* if $\sup_{h\in[H], s\in\mathcal{S}_h} \big(v^\star_h(s) - v^\pi_h(s)\big) \le \delta$ for every $(M,\varphi) \in \mathcal{M}_{H,d}$. Its query cost is $C(\mathcal{P},H,d) = \sup_{(M,\varphi)\in\mathcal{M}_{H,d}} \sup_{s_{\mathrm{in}},h} \mathbb{E}[N]$.

**Theorem.** For $d$ and $H$ large enough and any $0 < \eta \le \frac12 - \frac{2}{\log_2(d-1)}$, every $\frac{9}{128}$-sound planner satisfies

$$
C(\mathcal{P},H,d) = \Omega\Big(\min\big\{ e^{(d-1)^{2\eta}/8},\ 2^{-H} d^{H(\frac12-\eta)} \big\}\Big).
$$

Choosing $\eta = \frac12 - \frac{2}{\log_2(d-1)}$ gives $C(\mathcal{P},H,d) = \min\big(e^{\Omega(d)}, \Omega(2^H)\big)$. The explicit form of the bound is proved for $d \ge 18$ and $H \ge 1$. In the $\alpha$-discounted setting with $\alpha \ge 2/3$ the same construction gives query complexity $e^{\Omega(d)}$.

**Scope.** This is an information-theoretic bound on queries; it holds for planners with unlimited computation. The hard instances have deterministic transitions, rewards that are deterministic except at the last stage, and a number of actions $k \approx e^{d^{2\eta}/8}$ that grows exponentially; the bound says nothing directly about small action sets. The source also shows that least-squares value iteration with a near-optimal design is $\delta$-sound with $\tilde O(H^5(2d)^{H+1}/\delta^2)$ queries, exponential in $H$.

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on


- [Uniform value loss bounds the probability of a large action gap](soundness-implies-transition-soundness.md)

## Expansion

Definition 5 imposes $(\delta,\zeta)$-transition soundness when the planner's output has an optimal action gap of at least $\delta$ with probability at most $\zeta$ at every reachable stage and state on each instance in the class. The two policy-level implications in Proposition 6 give [transition soundness from uniform value loss](soundness-implies-transition-soundness.md), which reduces the lower bound to transition-sound planners, and [uniform value loss from transition soundness](transition-soundness-implies-soundness.md), which gives the horizon-dependent converse.

The geometric input still needs a page for Lemma 12: for $\gamma>0$ and positive integers $k,d_0$ with $d_0\ge\lceil8\log(k)/\gamma^2\rceil$, there are $k$ distinct Euclidean unit vectors in $\mathbb R^{d_0}$ whose pairwise inner products have absolute value at most $\gamma$. The constant $8$ gives the action count $k=\lfloor\exp((d-1)^{2\eta}/8)\rfloor$ in Section 4.2. The hard-instance steps in Sections 4.2–4.5 also remain: construct the $k$ models $M_a$ with common states, actions, and features; use a tree of action sequences without repetitions and a reward-free chain entered after the designated action; verify exact realizability, optimality of the designated action, and an initial gap of at least $1/4$ for every other action. The construction amplifies the value signal backward from the noisy final rewards by a factor of order $d^{1/2-\eta}$ per stage.

The comparison and cost steps remain separate from the soundness conversions. Sections 4.6–4.7 construct the symmetric test model $M_0$ and prove Eq. (6), namely $\Pr_{M_a}(a\notin A_{1:n})\ge\tfrac34\Pr_{M_0}(a\notin A_{1:n})$, where $A_{1:n}$ is the first $n$ action coordinates of the extended planner transcript. Lemma 11 uses $n\le\lfloor k/4\rfloor$ to find an action that appears with probability at most $1/4$ under $M_0$, then combines the comparison with transition soundness to force at least $9n/32$ expected queries on the corresponding $M_a$.

## Sources

- G. Weisz, P. Amortila and Cs. Szepesvári, "Exponential Lower Bounds for Planning in MDPs With Linearly-Realizable Optimal Action-Value Functions", Algorithmic Learning Theory (ALT 2021), PMLR 132:1237–1264. Numbers from arXiv:2010.01374v2: Section 2 (MDPs, $\mathcal{S}_h$), Assumptions 1 and 3, Definitions 2, 4, 5 and 7, Proposition 6, Theorem 9, Corollary 10, Lemmas 11–12, Sections 4.8 and 4.9 (proof and discounted case), Propositions 14–15. <https://arxiv.org/abs/2010.01374v2>
