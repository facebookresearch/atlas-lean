# Perfect Bayesian equilibrium of the two-type Spence signaling game

A perfect Bayesian equilibrium of the two-type Spence signaling game consists of type-contingent education choices, competitive employer wage responses, and posterior beliefs that satisfy sequential rationality at every signal and Bayes' rule on path.

In a [Spence job-market signaling game](spence-job-market-signaling-game.md) (with type space $\Theta = \{\theta_L, \theta_H\}$, prior $p \in (0, 1)$, and signal set $E = [0, \infty)$), a pure-strategy **perfect Bayesian equilibrium (PBE)** is a triple $(e^*(\cdot), w^*(\cdot), \mu(\cdot))$ comprising sender choices $e^*(\theta) \in E$, a wage schedule $w^* : E \to [\theta_L, \theta_H]$, and posterior beliefs $\mu : E \to [0, 1]$ (where $\mu(e) = \mathbb{P}(\theta_H \mid e)$) such that:

1. **Sender sequential rationality:** for each $\theta \in \{\theta_L, \theta_H\}$,

    $$
    e^*(\theta) \in \arg\max_{e \in E} \bigl\{ w^*(e) - c(e, \theta) \bigr\}.
    $$

2. **Receiver sequential rationality (competitive pricing):** for every $e \in E$,

    $$
    w^*(e) = \mu(e) \theta_H + \bigl(1 - \mu(e)\bigr) \theta_L.
    $$

3. **Bayesian updating on path:** if $e^*(\theta_H) \neq e^*(\theta_L)$, then $\mu(e^*(\theta_H)) = 1$ and $\mu(e^*(\theta_L)) = 0$ (separating equilibrium); if $e^*(\theta_H) = e^*(\theta_L) = e_p$, then $\mu(e_p) = p$ (pooling equilibrium). Beliefs at off-path signals $e \notin \{e^*(\theta_L), e^*(\theta_H)\}$ are unconstrained by Bayes' rule alone.

## Depends on

- [Spence job-market signaling game](spence-job-market-signaling-game.md)

## Proof depends on

None.

## Sources

- Andreu Mas-Colell, Michael D. Whinston, and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, ISBN 978-0-19-507340-9, Section 13.C (pp. 452–455).
- In-Koo Cho and David M. Kreps, "Signaling Games and Stable Equilibria", *The Quarterly Journal of Economics* 102(2):179–221, 1987, [doi:10.2307/1885060](https://doi.org/10.2307/1885060), Section III (pp. 187–195).
