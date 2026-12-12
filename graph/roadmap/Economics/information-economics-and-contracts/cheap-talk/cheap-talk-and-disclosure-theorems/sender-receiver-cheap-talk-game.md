# Sender–receiver cheap-talk game

A cheap-talk game is a signaling game in which an informed sender's messages are costless and unverifiable, so they matter only through the beliefs and action of the receiver they induce.

**Setting.** A measurable state space $\Theta$ with prior $\mu_0\in\Delta(\Theta)$, a message set $M$ with at least as many elements as needed to separate the states of interest, and an action set $Y$. Payoffs $u^S(y,\theta)$ and $u^R(y,\theta)$ do not depend on the message.

**Definition (cheap-talk equilibrium).** A perfect Bayesian equilibrium is a sender strategy $\sigma:\Theta\to\Delta(M)$, a receiver strategy $\rho:M\to\Delta(Y)$ and beliefs $\mu:M\to\Delta(\Theta)$ such that:

- every message in the support of $\sigma(\cdot\mid\theta)$ maximizes $\int_Y u^S(y,\theta)\,\rho(dy\mid m)$ over $m\in M$;
- for every $m$, $\rho(\cdot\mid m)$ is supported on

    $$
    \arg\max_{y\in Y}\int_\Theta u^R(y,\theta)\,\mu(d\theta\mid m);
    $$

- On standard Borel state and message spaces, $\mu(\cdot\mid m)$ is a regular conditional distribution under the prior and sender strategy, defined up to induced-message null sets. In a finite message space, Bayes' rule determines it at every positive-probability message.

**Conventions.** A babbling equilibrium exists whenever the receiver has a best response to the prior: prescribe that action after every message and assign the prior after every message. The leading uniform-quadratic case has $\Theta=[0,1]$, $\mu_0$ uniform, $u^R=-(y-\theta)^2$ and $u^S=-(y-\theta-b)^2$ with bias $b>0$; there an equilibrium with $N$ intervals exists if and only if $2N(N-1)b<1$. An equilibrium outcome is the induced joint law of $(\theta,y)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Crawford, V. P. and Sobel, J. (1982). Strategic Information Transmission. Econometrica 50, 1431–1451](https://www.jstor.org/stable/1913390)
- [Krishna, V. and Morgan, J. (2001). A Model of Expertise. The Quarterly Journal of Economics 116, 747–775](https://doi.org/10.1162/00335530151144159)
- [Krishna, V. and Morgan, J. (2004). The art of conversation: eliciting information from experts through multi-stage communication. Journal of Economic Theory 117, 147–179](https://doi.org/10.1016/j.jet.2003.09.008)
