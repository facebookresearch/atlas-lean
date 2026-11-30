# Posterior distribution on hypotheses

Let $H$ be a finite set of hypotheses with prior $\pi$, $D$ a finite set of data, and $L(h)$ a probability distribution on $D$ for each hypothesis $h$. The posterior given a datum $d$ is $P(h \mid d) = \pi(h) L(h)(d) / P(d)$ when the predictive probability $P(d)$ is positive; when $P(d) = 0$ the posterior is defined to be the prior. If the prior is positive on every hypothesis, $P(d) > 0$ for every datum with positive likelihood under some hypothesis (`predictive_pos`), so the second case does not arise for such data.
