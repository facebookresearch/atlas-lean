# Mechanisms followed by efficient renegotiation

Two agents $i = 1, 2$ both observe a state $\theta \in \Theta = [\underline\theta, \bar\theta]$. A *mechanism* consists of message sets $M_1, M_2$ and functions $x : M_1 \times M_2 \to X$ and $t_1, t_2 : M_1 \times M_2 \to \mathbb{R}$ with $t_1 + t_2 = 0$, where the decision space $X$ is a compact metric space. After a mechanism prescribes $(x, t_1, t_2)$ in state $\theta$, renegotiation gives agent $i$ the payoff $u_i(x, \theta) + t_i$, where $u_i$ is continuous in $x$, differentiable in $\theta$, with $\partial u_i / \partial \theta$ continuous on $X \times \Theta$, and $u_1(x, \theta) + u_2(x, \theta) = Z(\theta)$ for all $x$ and $\theta$. A *utility mapping* $(U_1, U_2) : \Theta \to \mathbb{R}^2$ is *implementable* if some mechanism has, in every state $\theta$, a Nash equilibrium $(m_1, m_2)$ of the game with payoffs $u_i(x(m_1, m_2), \theta) + t_i(m_1, m_2)$ such that $U_i(\theta) = u_i(x(m_1, m_2), \theta) + t_i(m_1, m_2)$ for $i = 1, 2$; an *agent $i$ option mechanism* is one in which $M_{-i}$ has a single element. A utility mapping is *generated* by a measurable decision rule $x : \Theta \to X$ if for $i = 1, 2$ and all $\theta$

$$
U_i(\theta) = U_i(\underline\theta) + \int_{\underline\theta}^\theta \frac{\partial u_i}{\partial \theta}(x(s), s)\, ds.
$$

The single-crossing property SCP$_i$ holds if $X \subseteq \mathbb{R}$ and $\partial u_i(x, \theta)/\partial \theta$ is strictly increasing in $x$ for every $\theta$; Condition $\pm$ holds if there are $x_-, x_+ \in X$ with

$$
\partial u_1(x_-, \theta)/\partial\theta \le \partial u_1(x, \theta)/\partial\theta \le \partial u_1(x_+, \theta)/\partial\theta
$$

for all $x \in X$ and $\theta \in \Theta$. Every implementable mapping satisfies $U_1 + U_2 = Z$, and the integral above exists because $\partial u_i/\partial\theta$ is bounded on the compact set $X \times \Theta$.

## Depends on

None: the page introduces every object it uses.

## Proof depends on

None: the last two claims follow from the definitions.

## Sources

- I. Segal and M. D. Whinston, "The Mirrlees approach to mechanism design with renegotiation (with applications to hold-up and risk sharing)", *Econometrica* 70(1) (2002), 1–45: Section 2, the model, condition (1), Definition 1, SCP$_i$ and Condition $\pm$.
