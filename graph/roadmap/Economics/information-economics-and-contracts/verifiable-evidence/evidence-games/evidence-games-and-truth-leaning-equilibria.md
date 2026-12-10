# Evidence games and truth-leaning equilibria

An agent's type $t$ lies in a finite set $T$ and is drawn from a prior $p \in \Delta(T)$ with $p_t > 0$ for all $t$. For each type $t$ a set $L(t) \subseteq T$ of messages is available, with (L1) $t \in L(t)$ and (L2) $s \in L(t)$ and $r \in L(s)$ imply $r \in L(t)$. The agent's payoff is the reward $x \in \mathbb{R}$; the principal's payoff from rewarding type $t$ with $x$ is $h_t(x)$, where each $h_t$ is differentiable and (SP) for every $q \in \Delta(T)$ the function $h_q = \sum_t q_t h_t$ is *single-peaked*: there is $v(q)$ with $h_q'(v(q)) = 0$, $h_q' > 0$ on $(-\infty, v(q))$ and $h_q' < 0$ on $(v(q), \infty)$. Write $v(t) = v(\mathbf 1_t)$, and $v(R) = v(p \mid R)$ for nonempty $R \subseteq T$.

In the game $\Gamma$ the agent learns $t$ and sends a message $s \in L(t)$ according to a strategy $\sigma(\cdot \mid t) \in \Delta(T)$ supported in $L(t)$, and the principal then chooses a reward $\rho(s)$. With $\bar\sigma(s) = \sum_t p_t\sigma(s \mid t)$ and, when $\bar\sigma(s) > 0$, the posterior $q_t(s) = p_t\sigma(s \mid t)/\bar\sigma(s)$, the pair $(\sigma, \rho)$ is an *equilibrium* if (A) $\sigma(s \mid t) > 0$ implies $\rho(s) = \max_{s' \in L(t)} \rho(s')$, and (P) $\bar\sigma(s) > 0$ implies $\rho(s) = v(q(s))$. Its *outcome* is $\pi \in \mathbb{R}^T$ with $\pi_t = \max_{s \in L(t)} \rho(s)$.

For $\varepsilon = (\varepsilon_t, \varepsilon_{t|t})_{t \in T}$ with $\varepsilon_t > 0$ and $0 < \varepsilon_{t|t} \le 1$, the game $\Gamma^\varepsilon$ adds $\varepsilon_t$ to the agent's payoff when type $t$ sends $t$ and requires $\sigma(t \mid t) \ge \varepsilon_{t|t}$; an equilibrium of $\Gamma^\varepsilon$ is a pair in which each $\sigma(\cdot \mid t)$ maximizes $\sum_s \sigma(s \mid t)(\rho(s) + \varepsilon_t\mathbf 1\{s = t\})$ over these constrained strategies and $\rho(s) = v(q(s))$ for all $s$. An equilibrium of $\Gamma$ is *truth-leaning* if it is the limit of equilibria of $\Gamma^{\varepsilon^n}$ for some sequence $\varepsilon^n \to 0$. Two further conditions on an equilibrium are (A0) if $\rho(t) = \max_{s \in L(t)} \rho(s)$ then $\sigma(t \mid t) = 1$, and (P0) if $\bar\sigma(s) = 0$ then $\rho(s) = v(s)$.

With commitment, the principal chooses a reward scheme $\rho : T \to \mathbb{R}$ first, and type $t$ obtains $\pi_t = \max_{s \in L(t)} \rho(s)$. A vector $\pi \in \mathbb{R}^T$ is an *optimal mechanism outcome* if it arises from some reward scheme and maximizes $H(\pi) = \sum_t p_t h_t(\pi_t)$ among all such vectors. By (L1) and (L2), the vectors that arise from reward schemes are exactly those satisfying (IC) $\pi_t \ge \pi_s$ whenever $s \in L(t)$: such a $\pi$ arises from $\rho = \pi$, and conversely $s \in L(t)$ gives $L(s) \subseteq L(t)$.

## Depends on

None: the page introduces every object it uses.

## Proof depends on

None: the claim about (IC) is shown in the text.

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Section III (the model, single-peakedness, evidence and truth, the game and its equilibria, truth-leaning equilibria and conditions (A0) and (P0), mechanisms and the (IC) constraints).
