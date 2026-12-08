# Sustainable mechanisms with a self-interested politician

In the [dynamic Mirrlees economy](dynamic-mirrlees-economy.md), resources are allocated by a politician drawn from a large set of
identical potential politicians, who never produce and, once replaced, have no access to capital markets. A politician consuming
rents $x_t, x_{t+1}, \dots$ gets $\sum_{s=0}^\infty \delta^s v(x_{t+s})$.

*Assumption 3 (politician utility)*: $v : \mathbb{R}_+ \to \mathbb{R}$ is twice continuously differentiable and concave, $v'(x) > 0$ for
all $x \ge 0$, $v(0) = 0$, and $\delta \in (0, 1)$.

A *submechanism* at time $t$ is a pair $M_t = (\tilde c_t, \tilde l_t)$ of maps from histories of messages $z^t \in Z^t = \prod_{s \le t} Z_s$
(for general message spaces $Z_s$) to consumption $\tilde c_t(z^t) \ge 0$ and labour $\tilde l_t(z^t) \in [0, \bar l]$, including a message
$z^\emptyset$ after which the individual supplies zero labour and receives zero consumption (freedom of labour supply); $\mathcal M_t$ is
the set of *feasible* submechanisms, those that contain $z^\emptyset$ and satisfy the period resource constraint of stage 4 below
(the source leaves it implicit; here, the politician's rents and the citizens' consumption do not exceed output, so that $K_{t+1} \ge 0$). A *social plan* $(M, x)$ is a sequence of submechanisms $M = (M_t)_t$ and politician rents
$x = (x_t)_t$. In period $t$, with politician $\iota_t$ in power and capital $K_t$:

1. the politician offers a submechanism $\tilde M_t \in \mathcal M_t$;
2. each individual sends a message, which with his past messages fixes his labour $\tilde l_t(z^{i,t})$;
3. output $F(K_t, L_t)$ is produced, with $L_t = \int_I \tilde l_t(z^{i,t})\,di$;
4. the politician either keeps the submechanism ($\xi_t = 0$), consuming $\tilde x_t \le F(K_t, L_t)$, so that
   $K_{t+1} = F(K_t, L_t) - \tilde x_t - \int_I \tilde c_t(z^{i,t})\,di$, or deviates ($\xi_t = 1$), choosing $\tilde x'_t \le F(K_t, L_t)$
   and a new consumption function $\tilde c'_t$, so that $K_{t+1} = F(K_t, L_t) - \tilde x'_t - \int_I \tilde c'_t(z^{i,t})\,di$;
5. the citizens jointly decide whether to replace the politician ($\rho_t = 1$) or keep him ($\rho_t = 0$), at no cost.

The politician's strategy maps the public history and the history of all reports to actions $(\tilde M_t, \xi_t, \tilde x_t, \tilde x'_t,
\tilde c'_t)$; a citizen's reporting strategy maps his type history, his past messages and the public history to a message; the
electoral decision maps the public history and the politician's current actions to $\{0, 1\}$. An *equilibrium* is a perfect Bayesian
equilibrium of this game. A mechanism $M$ is *sustainable* if for some rents $x$ there is an equilibrium whose politician strategy, on
every public history reached with positive probability, offers $M_t$, keeps it ($\xi_t = 0$) and consumes $x_t$. A *best sustainable
mechanism* is a sustainable mechanism that maximizes the citizens' ex ante expected utility.

## Depends on

- [The dynamic Mirrlees economy](dynamic-mirrlees-economy.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 2.2 (politicians, Assumption 3), Section 2.3 (submechanisms and the timing of period $t$), Section 2.4 (social plans
  and strategies) and Section 2.5 (Definitions 1 and 2), and the definition of the best sustainable mechanism in Section 3.1.
