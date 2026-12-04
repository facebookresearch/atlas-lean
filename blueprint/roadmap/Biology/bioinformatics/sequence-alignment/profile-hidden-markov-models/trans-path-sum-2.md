# Transition-count path sums of a hidden Markov model

Let $h$ be a hidden Markov model
with a finite set of states $S$ and real weights, and let $x_0, x_1, \dots$ be observations. For
states $i, j, m$ and $t \in \mathbb{N}$, the transition-count path sum is

$$t_{i,j}(t, m) = \sum_{z} p_t(z)\, n_{i,j}(z),$$

the sum running over the state paths $z = (z_0, \dots, z_t) \in S^{t+1}$ with $z_t = m$, where
$p_t(z)$ is the joint weight of $z$ and $x_0, \dots, x_t$ and $n_{i,j}(z)$ is the number of
$k < t$ with $z_k = i$ and $z_{k+1} = j$.

## Sources

- Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Methods, the definition of $t_{i,j}(t, m)$ before Eq. (3); the source's time $t + 1$ and observations $o_1, \dots, o_{t+1}$ are the time $t$ and $x_0, \dots, x_t$ here.
