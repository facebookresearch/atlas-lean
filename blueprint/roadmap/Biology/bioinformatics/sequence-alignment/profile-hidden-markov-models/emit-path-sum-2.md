# Emission-count path sums of a hidden Markov model

Let $h$ be a hidden Markov model with
a finite set of states $S$ and real weights, and let $x_0, x_1, \dots$ be observations. For states
$i, m$, a symbol $\gamma$ and $t \in \mathbb{N}$, the emission-count path sum is

$$e_i(\gamma, t, m) = \sum_{z} p_t(z)\, c_{i,\gamma}(z),$$

the sum running over the state paths $z = (z_0, \dots, z_t) \in S^{t+1}$ with $z_t = m$, where
$p_t(z)$ is the joint weight of $z$ and $x_0, \dots, x_t$ and $c_{i,\gamma}(z)$ is the number of
$k \le t$ with $z_k = i$ and $x_k = \gamma$.

## Sources

- Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Methods, the definition of $e_i(\gamma, t, m)$ before Eq. (5); the source's time $t + 1$ and observations $o_1, \dots, o_{t+1}$ are the time $t$ and $x_0, \dots, x_t$ here.
