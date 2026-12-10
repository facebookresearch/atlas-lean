# Markovian causal trace

Let $X$ and $A$ be sets of states and actions, not necessarily
finite or nonempty. A causal trace $c$ is *Markovian* when there is a function
$f : A \times X \to [0, \infty)$ with $c_s(b, h_s) = f(b, x_s)$ for every $s \ge 1$, every history
$h_s$ of length $s$ with last state $x_s$, and every action $b \in A$: the same function at every
time, of the action and the last state only.

In Lean it is `c.IsMarkovian`, with `f : A → X → ℝ` nonnegative and `History.last s h` the last
state.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2, Section 3.2 (p. 5): "We will assume that $c_s = c_s(a_s, \mathcal F_s) = c(a_s, x_s)$ is Markovian, in the sense that it depends on $x_s, a_s$ (as well as the policies $\pi$ and $\mu$) only but not on the full past history."
