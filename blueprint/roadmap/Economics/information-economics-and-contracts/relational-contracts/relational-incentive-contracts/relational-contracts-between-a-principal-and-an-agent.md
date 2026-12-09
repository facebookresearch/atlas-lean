# Relational contracts between a principal and an agent

A risk-neutral principal and agent can trade at dates $t = 0, 1, 2, \dots$ with common discount factor $\delta \in [0, 1)$. At date $t$ the principal offers a fixed salary $w_t \in \mathbb{R}$ and a contingent payment $b_t : \Phi \to \mathbb{R}$, and the agent accepts ($d_t = 1$) or rejects ($d_t = 0$). After acceptance the agent observes a cost parameter $\theta_t$, drawn independently over time from a probability distribution $P$ with full support on $\Theta = [\underline\theta, \bar\theta]$, chooses an action $e_t \in \mathcal E \subset [0, \bar e]$ at cost $c(e_t, \theta_t)$, nondecreasing in $e$ on $\mathcal E$ with $c(0, \theta) = 0$, and the principal receives a benefit $y_t$ with distribution $F(\cdot \mid e_t)$ on $\mathcal Y = [\underline y, \bar y]$; $S(e, \theta) = \mathbb{E}_y[y \mid e] - c(e, \theta)$ is the expected joint surplus. Assume $\underline\theta \le \bar\theta$, $\underline y \le \bar y$, $0 \in \mathcal E$, that $\mathcal E$ is measurable, that $c$ is jointly measurable on $\mathbb R \times \mathbb R$, and that $F$ is a measurable probability kernel. Full support means that every nonempty relatively open subset of $\Theta$ has positive $P$-measure.

The agent observes $(\theta_t, e_t, y_t)$, and both parties observe the _performance outcome_ $\varphi_t$, consisting of $y_t$ and a fixed, model-specified observable subset of $\{\theta_t, e_t\}$; $\Phi$ is the set of its possible realizations. After acceptance the principal must pay $w_t$; the payment $b_t(\varphi_t)$ is then made or withheld, the decision belonging to the principal if $b_t > 0$ and to the agent if $b_t < 0$, and $W_t$ is the total payment, so that the agent gets $W_t - c(e_t, \theta_t)$ and the principal $y_t - W_t$. After a rejection the agent gets $\bar u$ and the principal $\bar\pi$, with $\bar s = \bar u + \bar\pi$ and $\max_e S(e, \theta) > \bar s \ge S(0, \theta)$ for all $\theta$; the maximum over admissible efforts is attained. A rejection records no performance signal and zero transfer.

Strategies are pure. An admissible strategy profile has measurable Markov period kernels induced by its decisions: after acceptance a fresh cost is drawn from $P$, effort is chosen, and benefit is drawn from $F(\cdot \mid e)$; after rejection the rejected round is appended deterministically. For every public history and each party, every discounted stage payoff is integrable and the sum of its expected absolute values is finite.

The payoffs from date $t$ are

$$
\pi_t = (1 - \delta)\,\mathbb{E}\sum_{\tau \ge t} \delta^{\tau - t}\{d_\tau(y_\tau - W_\tau) + (1 - d_\tau)\bar\pi\}, \qquad u_t = (1 - \delta)\,\mathbb{E}\sum_{\tau \ge t} \delta^{\tau - t}\{d_\tau(W_\tau - c(e_\tau, \theta_\tau)) + (1 - d_\tau)\bar u\}.
$$

A _relational contract_ specifies, for every date and every finite public history

$$
h^t = (w_0, d_0, \varphi_0, W_0, \dots, w_{t-1}, d_{t-1}, \varphi_{t-1}, W_{t-1}),
$$

the compensation to offer and pay, the agent's acceptance decision, and his action as a function of $\theta_t$. Acceptance, effort, and payment prescriptions may also depend on the current offer. A contract is represented by a public plan together with an admissible induced realization whose strategy profile is the lift of that plan. A public period stores the salary and an optional accepted $(\varphi_t, W_t)$ pair, with acceptance encoded by its presence. Finite histories carry the measurable space induced by their length-indexed tuple representation, and optional values carry the measurable space induced by the disjoint union with a singleton.

Continuation play after a public history $h$ starts with an empty list of subsequent rounds. A unilateral continuation strategy may use the agent's private observations or the principal's own offers made since that public history. A relational contract is _self-enforcing_ if it is a perfect public equilibrium of this repeated game: after every public history, neither party can obtain a higher normalized expected continuation payoff through any admissible unilateral continuation strategy, holding the other party's strategy fixed. It is _optimal_ if it is self-enforcing and no self-enforcing contract gives a higher expected joint surplus $u_0 + \pi_0$.

The definition specifies the three classes together as a triple of sets of public plans with their induced realizations: the relational-contract set, the self-enforcing-contract set, and the optimal-contract set, each exactly characterized by its defining conditions. Self-enforcement and optimality are refinements, not requirements on every relational contract. The definition selects no particular contract and makes no assertion that either refined class is nonempty.

## Expansion

Statement prerequisites:

None: the definition introduces every object it uses.

Proof prerequisites:

None: a definition has no proof.

## Sources

- J. Levin, "Relational incentive contracts", *American Economic Review* 93(3) (2003), 835–857: Section I, the agency problem and relational contracts. The source requires only that perfect public equilibrium play after each public history be a Nash equilibrium.
