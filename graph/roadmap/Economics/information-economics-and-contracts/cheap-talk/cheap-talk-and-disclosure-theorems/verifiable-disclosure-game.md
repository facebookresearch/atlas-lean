# Verifiable disclosure game

In a verifiable disclosure game the sender cannot lie: every message is hard evidence that is true in the realized state, and the receiver draws inferences both from what is revealed and from what is withheld.

**Setting.** A state space $\Theta$ with prior $\mu_0$, an action set $Y$ and payoffs $u^S(y,\theta)$, $u^R(y,\theta)$. Messages are subsets of $\Theta$; the feasible messages in state $\theta$ form a nonempty family

$$
M(\theta)\subseteq\{m\subseteq\Theta:\theta\in m\}.
$$

Evidence is full if $\{\theta\}\in M(\theta)$ for every $\theta$, and withholding is available if $\Theta\in M(\theta)$ for every $\theta$.

**Definition (disclosure equilibrium).** A perfect Bayesian equilibrium consists of a sender strategy choosing messages in $M(\theta)$, a receiver strategy and beliefs such that the sender best-responds, the receiver best-responds to $\mu(\cdot\mid m)$, Bayes' rule holds on path, and every belief, on or off path, is supported on the set of states in which $m$ is feasible:

$$
\mu\big(\{\theta: m\in M(\theta)\}\mid m\big)=1.
$$

**Conventions.** Beliefs are skeptical if after $m$ they concentrate on the feasible states least favorable to the sender. Unlike cheap talk, the message set depends on the state, so a fully revealing outcome can be supported without the sender being indifferent across messages.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Seidmann, D. and Winter, E. (1997). Strategic Information Transmission with Verifiable Messages. Econometrica 65, 163–169](https://doi.org/10.2307/2171817)
- [Lipman, B. and Seppi, D. (1995). Robust Inference in Communication Games with Partial Provability. Journal of Economic Theory 66, 370–405](https://doi.org/10.1006/jeth.1995.1046)
- Contrasting unverifiable model: [Krishna, V. and Morgan, J. (2001). A Model of Expertise. The Quarterly Journal of Economics 116, 747–775](https://doi.org/10.1162/00335530151144159)
