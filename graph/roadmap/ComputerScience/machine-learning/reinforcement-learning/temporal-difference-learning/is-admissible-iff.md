# Admissibility as a bound by the ratio of the policies

Let $X$ and $A$ be sets of states and
actions, not necessarily finite or nonempty, let $\pi$ and $\mu$ be stationary policies that assign
a finitely supported probability distribution on $A$ to each state and let $c$ be a causal trace.
Then $c$ is admissible for $(\pi, \mu)$ if and only if

$$c_s(b, h_s) \le \frac{\pi(b \mid x_s)}{\mu(b \mid x_s)}$$

for every $s \ge 1$, every history $h_s$ of length $s$ with last state $x_s$, and every action $b$
with $\mu(b \mid x_s) > 0$; at the actions with $\mu(b \mid x_s) = 0$ admissibility imposes no
condition on $c_s(b, h_s)$.
