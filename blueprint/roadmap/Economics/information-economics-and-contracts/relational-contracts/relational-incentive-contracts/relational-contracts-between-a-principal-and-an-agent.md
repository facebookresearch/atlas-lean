# Relational contracts between a principal and an agent

A risk-neutral principal and agent can trade at dates $t = 0, 1, 2, \dots$ with common discount factor $\delta \in [0, 1)$. At date $t$ the principal offers a fixed salary $w_t \in \mathbb{R}$ and a contingent payment $b_t : \Phi \to \mathbb{R}$, and the agent accepts ($d_t = 1$) or rejects ($d_t = 0$). After acceptance the agent observes a cost parameter $\theta_t$, drawn independently over time from a distribution $P$ with support $\Theta = [\underline\theta, \bar\theta]$, chooses an action $e_t \in \mathcal E \subset [0, \bar e]$ at cost $c(e_t, \theta_t)$, increasing in $e$ with $c(0, \theta) = 0$, and the principal receives a benefit $y_t$ with distribution $F(\cdot \mid e_t)$ on $\mathcal Y = [\underline y, \bar y]$; $S(e, \theta) = \mathbb{E}_y[y \mid e] - c(e, \theta)$ is the expected joint surplus. The agent observes $(\theta_t, e_t, y_t)$, and both parties observe the *performance outcome* $\varphi_t \subseteq \{\theta_t, e_t, y_t\}$, which contains $y_t$; $\Phi$ is the set of its possible realizations. The principal must pay $w_t$; the payment $b_t(\varphi_t)$ is then made or withheld, the decision belonging to the principal if $b_t > 0$ and to the agent if $b_t < 0$, and $W_t$ is the total payment, so that the agent gets $W_t - c(e_t, \theta_t)$ and the principal $y_t - W_t$. After a rejection the agent gets $\bar u$ and the principal $\bar\pi$, with $\bar s = \bar u + \bar\pi$ and $\max_e S(e, \theta) > \bar s \ge S(0, \theta)$ for all $\theta$. The payoffs from date $t$ are

$$
\pi_t = (1 - \delta)\,\mathbb{E}\sum_{\tau \ge t} \delta^{\tau - t}\{d_\tau(y_\tau - W_\tau) + (1 - d_\tau)\bar\pi\}, \qquad u_t = (1 - \delta)\,\mathbb{E}\sum_{\tau \ge t} \delta^{\tau - t}\{d_\tau(W_\tau - c(e_\tau, \theta_\tau)) + (1 - d_\tau)\bar u\}.
$$

A *relational contract* specifies, for every date and every public history

$$
h^t = (w_0, d_0, \varphi_0, W_0, \dots, w_{t-1}, d_{t-1}, \varphi_{t-1}, W_{t-1}),
$$

the compensation to offer and pay, the agent's acceptance decision, and his action as a function of $\theta_t$. It is *self-enforcing* if it is a perfect public equilibrium of this repeated game, and *optimal* if no self-enforcing contract gives a higher expected joint surplus $u_0 + \pi_0$.

## Depends on

None: the definition introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Sources

- J. Levin, "Relational incentive contracts", *American Economic Review* 93(3) (2003), 835–857: Section I, the agency problem and relational contracts. The source requires only that perfect public equilibrium play after each public history be a Nash equilibrium.
