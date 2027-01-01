# Is Stationary Gene

A stationary gene with activation and inactivation rates $a,b\ge 0$, $a+b>0$.
The process is jointly measurable, with `true` denoting activity. Its active probability is
$\delta=a/(a+b)$ at every time. Given the whole history up to $s$, the probability of activity
at $t\ge s$ is $\delta+(Y(s)-\delta)e^{-(a+b)(t-s)}$, identifying the states with zero and one.
The transition rule is integrated over each past event, including those of probability zero.

## Sources

- [V. Fromion, E. Leoncini and P. Robert, *Stochastic Gene Expression in Cells: A Point Process Approach* (arXiv, 2012, §2, model) (not read; unverified)](<https://arxiv.org/abs/1206.0362>).
