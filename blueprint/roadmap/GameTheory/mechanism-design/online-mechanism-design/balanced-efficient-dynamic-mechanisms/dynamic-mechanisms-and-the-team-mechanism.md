# Dynamic mechanisms and the team mechanism

There are $I$ agents and periods $t = 0, 1, \dots$. In each period agent $i$ privately observes a state $\theta_t^i \in \Theta^i$, all observe a public state $\theta_t^0 \in \Theta^0$, a public decision $x_t \in X$ is made and each agent receives a transfer $y_t^i$; agent $i$'s payoff is $\sum_t \delta^t (u_i(x_t, \theta_t) + y_t^i)$ with $\delta \in (0, 1)$ and $u_i$ bounded and measurable. The initial state is public and $\theta_{t+1}$ is drawn from $\mu(x_t, \theta_t)$. In a direct Markov mechanism $(\chi, \psi)$ agents report their private states each period, the decision is $\chi(\theta)$ and transfers are $\psi(\theta)$; equilibria are perfect Bayesian equilibria in truthtelling strategies. With $s(x, \theta) = \sum_i u_i(x, \theta)$, an *efficient policy* $\chi^*$ and social value $S$ satisfy

$$
S(\theta) = s(\chi^*(\theta), \theta) + \delta\, \mathbb E_{\mu(\chi^*(\theta), \theta)} S(\tilde\theta) = \sup_{x \in X} \big[ s(x, \theta) + \delta\, \mathbb E_{\mu(x, \theta)} S(\tilde\theta) \big].
$$

The *team mechanism* uses $\chi^*$ and pays each agent the others' utilities, $\psi_i^*(\theta) = \sum_{j \ne i} u_j(\chi^*(\theta), \theta)$. Values are *private* if $u_i(x, \theta)$ depends only on $x$, $\theta^0$ and $\theta^i$; types are *independent* if

$$
\mu(x, \theta) = \mu_0(x, \theta^0) \cdot \prod_i \mu_i(x, \theta^0, \theta^i).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Susan Athey and Ilya Segal, "An Efficient Dynamic Mechanism", Econometrica 81(6) (2013), 2463–2485, doi:10.3982/ECTA6995, Sections 4–6, equations (1)–(2), Definitions 1–2 (pp. 2469–2473).
