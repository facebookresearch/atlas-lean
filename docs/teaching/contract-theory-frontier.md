# Frontier Seminar: Two Open Problems in Algorithmic Contract Design

*Status checked 2026-12-04. "Open" means two things: the cited source lists the question as open, and our search through that date found no resolution. That is evidence, not proof. Labels: **Settled (refereed)**, **Reported in a preprint**, **Open (as stated in source)**, **Not established**. Scope: frontier material only; it assumes the core course's hidden-action and multi-agent binary-action models.*

**Recent preprint results (context only).** We cite the authors' preprint statements separately from the refereed results below. Neither is an open problem assigned in this seminar.
- Approximation schemes for gross-substitutes rewards in the multi-agent binary-action model. **Reported in a preprint:** [arXiv:2609.34665](https://arxiv.org/abs/2609.34665).
  - Thm 3.1: the problem is APX-complete for explicitly represented OXS rewards, so there is no PTAS for gross substitutes unless P = NP.
  - Thm 4.1: weighted matroid rank rewards admit an EPTAS under value-oracle access.
- Minimax regret for online bounded contracts with outcome feedback. **Reported in a preprint:** [arXiv:2609.20353](https://arxiv.org/abs/2609.20353), Thms 3.1–3.2.
  - For every fixed number m ≥ 2 of outcomes (null outcome included), the regret is Θ̃_m(T^{m/(m+1)}).
  - This holds under that paper's Assumption 2.1: a response selection fixed before learning.

---

## Problem A: Subadditive rewards in the multi-agent binary-action model

**Model.** Following [arXiv:2211.05434](https://arxiv.org/abs/2211.05434):
- Agents N = [n]. Agent i either exerts effort at cost c_i ≥ 0 or shirks at no cost.
- The project succeeds (reward 1 to the principal) or fails (reward 0).
- Success probability f : 2^N → [0,1], with f(∅) = 0, f monotone, and f subadditive: f(S) + f(T) ≥ f(S ∪ T) for all S, T.
- A contract is a vector of success shares α ∈ ℝ_{≥0}^n.
- A set S is induced by α if the profile "exactly S works" is a pure Nash equilibrium. The principal is credited with the equilibrium she selects.

The source shows the optimum is a maximum over teams:
- Write f_i(S) = f(S) − f(S∖{i}).
- Call S **feasible** if every i ∈ S has c_i = 0 or f_i(S) > 0.
- For feasible S, let g(S) = (1 − Σ_{i∈S, c_i>0} c_i/f_i(S))·f(S). Pay c_i/f_i(S) to each positive-cost active agent on success, and zero to every other agent. No quotient is needed when both cost and marginal contribution are zero.
- OPT = max{ g(S) : S feasible }. The empty team is feasible with g(∅) = 0, so OPT ≥ 0.

Oracles:
- a value query takes S and returns f(S);
- a demand query takes nonnegative prices p ∈ ℝ_{≥0}^n and returns some set in argmax_S { f(S) − Σ_{i∈S} p_i }.

An algorithm is ρ-approximate if its output S is feasible and ρ·g(S) ≥ OPT.

**Known results.**
- **Upper bound. Settled (refereed).** The source's wording: "a simple polynomial-time O(n)-approximation for subadditive rewards with value oracles" ([arXiv:2211.05434](https://arxiv.org/abs/2211.05434), Remark 4.12; survey [arXiv:2412.16384](https://arxiv.org/abs/2412.16384), Observation 5.11).
  - The algorithm returns the best of ∅ and all feasible singletons.
  - Why it works: if g(S*) > 0, then every i ∈ S* has a feasible singleton, and g(S*) ≤ Σ_{i∈S*} g({i}).
  - So OPT ≤ n·max{0, max_i g({i})}. The empty team is the output when every singleton loses money.
- **Lower bound. Settled (refereed).** [arXiv:2211.05434](https://arxiv.org/abs/2211.05434), Thm 4.4: "For every randomized algorithm that performs only polynomially many value and demand queries, there is a subadditive function f such that the approximation ratio is Ω(√n) with high probability."
  - The journal version is J. ACM 73(2), 2026. Theorem numbers here follow the arXiv version.

**Open (as stated in source).** [arXiv:2510.15065](https://arxiv.org/abs/2510.15065), §4.6: "What is the best achievable approximation under subadditive rewards? The current bounds leave a gap between a lower bound of Ω(√n) and an upper bound of O(n)."

**Known special case.** For additive rewards, f(S) = Σ_{i∈S} v_i, with positive weights on the agents being hired:
- f_i(S) = v_i for i ∈ S, so each working agent's required share c_i/v_i is independent of the rest of the team. See [`Model.profit_marginalBonus_additive`](../../Domains/Economics/TeamContracts.lean).
- n value queries determine f;
- the case is NP-hard to solve exactly but admits an FPTAS ([arXiv:2211.05434](https://arxiv.org/abs/2211.05434), Propositions C.1–C.2).

**Exercise A (10 points): what singleton queries do and do not reveal.**
- (a) (4 pts) Take additive f with v = (1/2, 1/4, 1/4) and c = (1/16, 1/16, 1/32).
  - Show that g(S) = (1 − Σ_{i∈S} c_i/v_i)·Σ_{i∈S} v_i.
  - Compute g on every nonempty team and identify OPT.
  - Explain why adding agent 2 to the best team lowers the principal's utility.
- (b) (4 pts) Take n = 2, f({1}) = f({2}) = 1/2, and either f^A({1,2}) = 1 or f^B({1,2}) = 1/2. Let c_1 = c_2 = c ∈ (0, 1/4).
  - Check that f^A and f^B are both monotone and subadditive.
  - Show that the singleton values and g({i}) coincide under the two functions.
  - Show that {1,2} is feasible with g = 1 − 4c under f^A, and infeasible under f^B.
- (c) (2 pts) Prove g(S) ≤ Σ_{i∈S} g({i}) for every feasible S with g(S) ≥ 0, and check it on f^A.

*Key.*
- (a) The shares c_i/v_i are (1/8, 1/4, 1/8).
  - Singletons: g({1}) = 7/16, g({2}) = 3/16, g({3}) = 7/32.
  - Pairs: g({1,2}) = 15/32, g({1,3}) = 9/16, g({2,3}) = 5/16.
  - All three: g({1,2,3}) = 1/2.
  - OPT = 9/16, attained by {1,3}. Agent 2 adds 1/4 to f but takes a quarter of every unit of success.
- (b) Both functions satisfy f({1,2}) ≤ 1 = f({1}) + f({2}), and both are monotone.
  - Under either function, g({i}) = (1 − 2c)/2.
  - Under f^A each marginal is 1/2, so g = 1 − 4c.
  - Under f^B both marginals are 0 while c > 0, so {1,2} is infeasible.
- (c) If f(S) = 0, monotonicity and feasibility force f({i}) = c_i = 0 for all i ∈ S; both sides are zero. Otherwise let i ∈ S with c_i > 0. Feasibility gives f_i(S) > 0, and subadditivity gives f({i}) ≥ f_i(S) > 0, so {i} is feasible.
  - The shares satisfy c_i/f({i}) ≤ c_i/f_i(S), so 0 ≤ 1 − Σ_{j∈S} c_j/f_j(S) ≤ 1 − Σ_{j∈S} c_j/f({j}). Here sums run over agents with c_j > 0.
  - Combine with f(S) ≤ Σ_{i∈S} f({i}). Write F_i = f({i}) and a_i = c_i/F_i for positive-cost agents, a_i = 0 otherwise. Since 1 − Σa_i ≥ 0, g(S) ≤ (1 − Σa_i)ΣF_i ≤ Σ(1 − a_i)F_i: the omitted cross terms a_j F_i are nonnegative. The last sum is the desired singleton bound.
  - For i with c_i = 0, g({i}) = f({i}) ≥ 0.
  - Check on f^A: 1 − 4c ≤ 1 − 2c.

---

## Problem B: Learning bounded contracts under a single regularity condition

**Model.** Contract-query model of [arXiv:2402.14486](https://arxiv.org/abs/2402.14486), §3.3:
- One agent, fixed across queries. Its action set is unknown to the principal and possibly infinite. Action a has a cost and an outcome distribution D_a over m outcomes.
- The principal's values for the outcomes are known.
- The principal queries a contract t ∈ [0,H]^m (the source writes p) and observes one outcome drawn from D_{a*(t)}, where a*(t) is the agent's best response as defined in the source. Actions are never observed. Below, q_{a,j} denotes the probability D_a assigns to outcome j, and q_a the whole vector.
- An H-bounded contract pays at most H on every outcome. The learning goal and its accuracy ε are as defined in the source's §3.

**Regularity conditions.** Index outcomes by nondecreasing principal value, and let i, i' be actions with c_i < c_{i'}.
- **FOSD:** Σ_{ℓ≥j} q_{i',ℓ} ≥ Σ_{ℓ≥j} q_{i,ℓ} for every j.
- **MLRP, cross-product form:** q_{i',j'}·q_{i,j} ≥ q_{i',j}·q_{i,j'} for all j < j'.
  - This is our division-free rendering of "q_{i',j}/q_{i,j} increasing in j" (survey §2.1). The two agree when all probabilities are positive.
  - MLRP implies FOSD; FOSD does not imply MLRP (survey §2.1).
- **CDFP:** if an action's cost is a convex combination of two other actions' costs, its distribution first-order dominates the same convex combination of their distributions (survey §2.1).

Each cited result holds for its own source's definitions.

**Known results.**
- **Settled (refereed, EC 2024).** [arXiv:2402.14486](https://arxiv.org/abs/2402.14486), Thm 3.8: "Assuming FOSD and CDFP, there is a polynomial-time algorithm for learning the optimal H-bounded contract in the contract query model with query complexity at most Õ(m^{11}H^{10}/ε^{20})."
- **Without regularity.** The same paper (§1.1) says the regret lower bound of [arXiv:2211.05732](https://arxiv.org/abs/2211.05732) showed that "having an exponentially large T is unavoidable for an arbitrary contract design problem".

**Open (as stated in source).**
- Survey [arXiv:2412.16384](https://arxiv.org/abs/2412.16384), end of §7.3: "whether analogous sample complexity results can be obtained under weaker regularity assumptions (e.g., only one of FOSD or CDFP)".
- [arXiv:2610.17336](https://arxiv.org/abs/2610.17336), §6: "whether the exponential lower bound can be circumvented under additional structure, e.g., MLRP".

**One precise formalization (ours).** Fix the payment cap H = 1, a known reward vector in [0,1]^m, costs in [0,1], and a tie rule that favors the principal. For each class 𝒞 ∈ {FOSD, CDFP, MLRP}, does there exist an algorithm and a polynomial p such that, for every fixed-agent instance in 𝒞 with any finite number of actions and every 0 < ε < 1, at most p(m,1/ε) independent contract queries suffice to return a wage in [0,1]^m whose expected profit is within ε of the best such wage, with probability at least 2/3?
- Because MLRP ⊂ FOSD, a positive answer for FOSD gives one for MLRP.

**Not established.** We found no source showing whether the hard instances of [arXiv:2211.05732](https://arxiv.org/abs/2211.05732) or [arXiv:2609.20353](https://arxiv.org/abs/2609.20353) satisfy FOSD, CDFP or MLRP.

**Safe partial facts.**
- (i) *Best-response sets under a common shift.* On a fixed action menu, adding the same constant κ to every payment leaves the agent's best-response set unchanged. Here κ is any real number that keeps every payment nonnegative and within the bound.
  - The set of principal-favorable best responses is unchanged too: every tied action's profit falls by κ. The selected action itself stays the same if a fixed priority order resolves any remaining tie.
  - It need not be unchanged for an arbitrary selector that depends on the contract itself. This is why [arXiv:2609.20353](https://arxiv.org/abs/2609.20353) treats normalization separately (its Lemma 4.2).
- (ii) *Revealed-preference monotonicity.* For a fixed agent, if i is a best response to t and i' to t', then (q_{i'} − q_i)·(t' − t) ≥ 0.

**Exercise B (10 points): what two-outcome best replies do and do not reveal.** Two outcomes: success and failure. Actions k have cost c_k ≥ 0 and success probability q_k, and some action has zero cost. A bounded contract (t_S, t_F) ∈ [0,1]^2 has difference s = t_S − t_F ∈ [−1,1]. Instance I has actions (c, q) = (0, 0.2) and (0.1, 0.6). Instance I' adds (0.25, 0.7). Rewards are 1 for success and 0 for failure.
- (a) (3 pts)
  - Show that the best-response set depends on (t_S, t_F) only through s.
  - At a tie between actions 1 and 2, let the selector choose action 1 when t_F = 0 and action 2 otherwise. Give two contracts with the same s at which the actions tie but the selected action differs.
- (b) (2 pts) Show that if s < s', i is a best response at s and j at s', then q_i ≤ q_j.
- (c) (5 pts) Compare the two instances.
  - Show that for every s ∈ [−1,1] the two instances have the same best-response set.
  - Conclude that if both instances use the same selection on their common maximizing actions, every bounded contract induces the same outcome law and expected profit. No learner using bounded contracts can tell them apart, and the supremum of profit over bounded contracts is the same in both instances.
  - Show that if the two selections differ at s = 0.25, the outcome laws differ.
  - For the final question, use principal-favorable tie-breaking, not the selector from (a). What is the maximum expected profit in instance I, and which contract attains it?

*Key.*
- (a) The agent's utility is t_F + s·q_k − c_k, and t_F is common to all actions.
  - For s = 0.25, actions 1 and 2 tie: both give utility t_F + 0.05.
  - (t_S, t_F) = (0.25, 0) selects action 1; (0.5, 0.25) selects action 2.
- (b) Add the two best-response inequalities, s·q_i − c_i ≥ s·q_j − c_j and s'·q_j − c_j ≥ s'·q_i − c_i, to get (s' − s)(q_j − q_i) ≥ 0.
- (c) The added action is never a best response on [−1,1]:
  - for s < 0.5, action 1 beats it by 0.25 − 0.5s > 0;
  - for s ∈ [0.5, 1], action 2 beats it by 0.15 − 0.1s ≥ 0.05.
  - So the best-response sets coincide, and with the same selection the outcome laws coincide.
  - At s = 0.25 the set is {action 1, action 2}. Selecting action 1 in one instance and action 2 in the other gives success probabilities 0.2 and 0.6.
  - Under principal-favorable tie-breaking, `(t_S, t_F) = (0.25, 0)` selects action 2. At this same contract, principal profit is `0.45` from action 2 and `0.15` from action 1. Action 1 can earn at most `0.2`, attained at the zero wage. Action 2 is a best response only if `s ≥ 0.25`, so its profit `0.6(1 − s) − t_F` is at most `0.45`. The displayed contract therefore attains OPT.
  - With the selector from (a), `0.45` is only a supremum: equality in the action-2 bound requires `s = 0.25` and `t_F = 0`, where that selector chooses action 1. Paying just over `0.25` on success and zero on failure makes action 2 strict and approaches `0.45` from below.
  - Unbounded contracts can separate the instances: at s = 2 the added action gives 1.15, action 2 gives 1.1 and action 1 gives 0.4.

---

## Sources
- P. Dütting, M. Feldman, I. Talgam-Cohen, [Algorithmic Contract Theory: A Survey](https://arxiv.org/abs/2412.16384), Found. Trends TCS, 2024.
- P. Dütting, M. Feldman, I. Talgam-Cohen, [An Introduction to Contract Theory for Computer Scientists](https://arxiv.org/abs/2610.17336), ACM SIGecom Exchanges 24(1), 2026.
- M. Feldman, [Combinatorial Contract Design: Recent Progress and Emerging Frontiers](https://arxiv.org/abs/2510.15065), 2025.
- P. Dütting, T. Ezra, M. Feldman, T. Kesselheim, [Multi-Agent Contracts](https://arxiv.org/abs/2211.05434), J. ACM 73(2), 2026.
- M. Feldman, M. Schlesinger, S. Shani, [Settling the Complexity Landscape of Multi-Agent Contracts with Binary Actions](https://arxiv.org/abs/2609.34665), preprint, 2026.
- Y. Chen, Z. Chen, X. Deng, Z. Huang, [Are Bounded Contracts Learnable and Approximately Optimal?](https://arxiv.org/abs/2402.14486), EC 2024.
- B. Zhu, S. Bates, Z. Yang, Y. Wang, J. Jiao, M. I. Jordan, [The Sample Complexity of Online Contract Design](https://arxiv.org/abs/2211.05732), EC 2023.
- R. Ai, D. Simchi-Levi, H. Zhong, [Minimax-Optimal Online Contract Design with Unrestricted Bounded Contracts](https://arxiv.org/abs/2609.20353), preprint, 2026.
