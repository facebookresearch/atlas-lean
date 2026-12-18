# Random reshuffling epoch iteration

Let $n\ge 1$ be an integer and let $f_k\colon\mathbb R^d\to\mathbb R$ be
differentiable for each label $k\in I=\{1,\ldots,n\}$. The finite-sum
objective is the average

$$
f(x)=\frac{1}{n}\sum_{k=1}^n f_k(x).
$$

Fix a step size $\gamma>0$, an initial point $x_0\in\mathbb R^d$ and a
nonnegative integer $T$ of epochs. An order $\pi$ is a bijection from the
positions $\{0,\ldots,n-1\}$ to $I$, so $\pi(i)$ is the label used at
position $i$. For a prescribed start $x$ and order $\pi$, the epoch trace is
$x^0,\ldots,x^n$ with

$$
x^0=x,\qquad
x^{i+1}=x^i-\gamma\nabla f_{\pi(i)}(x^i)
\quad(0\le i\lt n),
$$

where $\nabla$ is the [coordinate gradient](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md). The recurrence is
deterministic once the order is given. A random reshuffling run of $T$
epochs draws the orders $\pi_0,\ldots,\pi_{T-1}$ independently, each a
[uniformly random rearrangement](../../../ComputerScience/randomized-algorithms/average-case-running-time/uniform-permutation.md)
of the list $(1,\ldots,n)$, sets $x_{t+1}=x_t^n$, where $x_t^0,\ldots,x_t^n$
is the epoch trace from the start $x_t$ along $\pi_t$, and records the
[data](../random-reshuffling-data.md) of the run: the objective, the epoch
trace at every prescribed start and order, and the joint law of the $T$
orders, the $T+1$ epoch starts $x_0,\ldots,x_T$ and the $T$ epoch traces.
Thus the labels are used without replacement within an epoch, but an order
may recur in another epoch. When $n=1$, the only order has $\pi(0)=1$ and
the epoch consists of one step, $x_{t+1}=x_t-\gamma\nabla f_1(x_t)$. When
$T=0$ the run consists of $x_0$ alone and draws no order.

## Remarks

The source's claims beyond the statement above. That, for every epoch and every history of the earlier orders of positive probability, each order is drawn with conditional probability $1/n!$ is on [Conditional law of the next reshuffling order](epoch-iteration.md), and the mass of a complete run is on [Mass of a prescribed reshuffling outcome](random-reshuffling-law-apply.md). Mishchenko, Khaled and Richtárik assume after equation (1) that "each fi : Rd → R is differentiable and smooth"; the iteration uses only differentiability.

## Sources

- Konstantin Mishchenko, Ahmed Khaled and Peter Richtárik, *Random Reshuffling: Simple Analysis with Vast Improvements*, Advances in Neural Information Processing Systems 33 (2020), <https://proceedings.neurips.cc/paper_files/paper/2020/file/c8cc6e90ccbff44c9cee23611711cdc4-Paper.pdf>, equation (1) for the objective, and §1.1, p. 2, with Algorithm 1, for the iteration and the fresh permutation at the start of each epoch: "In each epoch t of RR, we sample indices π0, π1, . . . , πn−1 without replacement from {1, 2, . . . , n}, i.e., {π0, π1, . . . , πn−1} is a random permutation of the set {1, 2, . . . , n}, and proceed with n iterates of the form x_t^{i+1} = x_t^i − γ∇f_{πi}(x_t^i), where γ > 0 is a stepsize. We then set xt+1 = x_t^n, and repeat the process for a total of T epochs." Also arXiv:2006.05988v3.
