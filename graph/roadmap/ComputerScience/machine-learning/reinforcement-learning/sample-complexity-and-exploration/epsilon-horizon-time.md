# Epsilon-horizon time of a discounted Markov decision process

For real numbers
$R_{\max}$, $\gamma$ and $\varepsilon$, the $\varepsilon$-horizon time is

$$\frac{1}{1-\gamma}\,\log\frac{R_{\max}}{\varepsilon(1-\gamma)},$$

where $\log$ is the natural logarithm, a quotient by $0$ is $0$, $\log 0 = 0$, and
$\log(-x) = \log x$.

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, Section 4: the lower bound on $T$ in Lemma 2, which they call the $\varepsilon$-horizon time of a discounted MDP whose payoff means lie between $0$ and $R_{\max}$.
