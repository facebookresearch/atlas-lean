# The stationary Lindley workload for ergodic increments

Let $(Z_j)_{j\in\mathbb Z}$ be a two-sided stationary ergodic sequence of integrable real random variables with $E[Z_0]<0$. Set

$$
W_n^*=\sup_{k\ge0}\sum_{j=0}^{k-1}Z_{n-j},\qquad n\in\mathbb Z,
$$

where the sum for $k=0$ is zero. Almost surely all these suprema are finite and attained, and

$$
W_{n+1}^*=\max(0,W_n^*+Z_{n+1}) \quad\text{for every }n\in\mathbb Z.
$$

The workload sequence $(W_n^*)_{n\in\mathbb Z}$ is stationary and ergodic. At time $0$, the value obtained by starting Lindley's recursion at zero at time $-N$ increases to $W_0^*$ as $N\to\infty$.

## Proof depends on

- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md): the backward sums tend to $-\infty$ because their normalized averages converge to $E[Z_0]<0$.

## Proof

On the canonical space $\mathbb R^{\mathbb Z}$ give the path its joint law and let $\theta$ be the left shift, $(\theta z)_j=z_{j+1}$. This shift is measurable, invertible, measure preserving and ergodic by stationarity and ergodicity of the path law. Its inverse is also measure preserving and ergodic: the invariant sets modulo null sets are the same for $\theta$ and $\theta^{-1}$. In particular the reversal $z\mapsto(z_{-j})_{j\in\mathbb Z}$ conjugates the inverse shift to the left shift on the reversed path law, so the reversed sequence is also stationary ergodic.

Apply the ergodic theorem to the zeroth coordinate under the inverse shift. The backward sum divided by $k$ tends to $E[Z_0]$, hence the sum tends to $-\infty$. The maximum therefore occurs at a finite $k$ almost surely. By stationarity and countability, this holds at all integer times on one event of probability one. Unrolling the recursion started at $-N$ gives at time zero the maximum of the backward sums of lengths $0,\dots,N$, which increases to the displayed supremum.

Separating out the empty sum at $n+1$ and removing the first term $Z_{n+1}$ from each nonempty sum gives the recursion for $W^*$. The supremum at time zero is a measurable function $F$ of the path, being a countable supremum of finite sums; assign it value zero where it is infinite. Then $W_n^*=F(\theta^n Z)$ almost surely. This representation makes the workload path a measurable factor of the shift: its law is stationary, and an invariant workload event pulls back to an invariant increment event, so its probability is zero or one.

## Background

- [A stationary law of Lindley's recursion from a random-walk supremum](stationary-law-of-the-lindley-recursion.md): the separate construction for independent, identically distributed increments.

## Sources

- L. Györfi and G. Morvai, “Queueing for ergodic arrivals and services,” in *Limit Theorems in Probability and Statistics*, Vol. II, János Bolyai Mathematical Society, Budapest, 2002, pp. 127–141, [author copy](https://math.bme.hu/~morvai/publications/papers/GyorfiMorvai2002ARX.pdf), §2.1, Theorem 1, proof Steps 1–2.
