# Posterior-mean persuasion problem

In a posterior-mean persuasion problem a sender commits to a signal about a real-valued state, and all payoffs depend on the receiver's belief only through its mean, so the sender effectively chooses a distribution of posterior means.

**Setting.** The state $\omega$ takes values in $[0,1]$ with prior CDF $F$ and mean $m_0=\int_0^1\omega\,dF(\omega)$. A signal is a Markov kernel $\pi$ from $[0,1]$ to a measurable realization space $S$. The sender's payoff is $u(m)$, where $m=\mathbb E[\omega\mid s]$ and $u:[0,1]\to\mathbb R$ is upper semicontinuous.

**Definition (posterior-mean persuasion problem).** A CDF $G$ on $[0,1]$ is induced by $\pi$ if it is the law of $\mathbb E[\omega\mid s]$ when $\omega\sim F$ and $s\sim\pi(\cdot\mid\omega)$. The problem is

$$
V(F)=\sup\Big\{\int_0^1 u\,dG:\ G\text{ is induced by some signal}\Big\}.
$$

**Conventions.** For a CDF $H$ on $[0,1]$ write $c_H(x)=\int_0^x H(t)\,dt$, a convex function with $c_H(1)=1-\text{mean}(H)$. No information induces $\delta_{m_0}$ and full information induces $F$.

## Depends on

- [Bayesian persuasion with signals](../../bayesian-persuasion/bayesian-persuasion-with-signals.md)

## Proof depends on

None.

## Sources

- [Gentzkow, M. and Kamenica, E. (2016). A Rothschild-Stiglitz Approach to Bayesian Persuasion. American Economic Review 106, 597–601](https://doi.org/10.1257/aer.p20161049)
- [Kolotilin, A. (2018). Optimal information disclosure: A linear programming approach. Theoretical Economics 13, 607–635](https://doi.org/10.3982/te1805)
