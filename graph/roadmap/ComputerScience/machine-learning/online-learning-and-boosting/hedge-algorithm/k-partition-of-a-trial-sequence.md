# $k$-partitions of a trial sequence and their loss

Consider prediction with expert advice by $n$ experts on the unit interval. A trial sequence
$S = ((x_1, y_1), \dots, (x_\ell, y_\ell))$ of length $\ell$ lists, for each trial $t$, the experts' predictions
$x_t = (x_{t,1}, \dots, x_{t,n}) \in [0, 1]^n$ and the outcome $y_t \in [0, 1]$; with a loss function
$L : [0, 1] \times [0, 1] \to [0, \infty]$, expert $i$ loses $L(y_t, x_{t,i})$ on trial $t$. For integers
$1 \le t \le t' \le \ell + 1$, the segment $[t..t')$ is the set of trials $t, t + 1, \dots, t' - 1$, on which expert $i$
loses

$$
L([t..t'), i) = \sum_{s=t}^{t'-1} L(y_s, x_{s,i}).
$$

Let $\ell$, $n$ and $k$ be positive integers with $k < \ell$. A *$k$-partition* $\mathcal{P}_{\ell,n,k,\mathbf{t},\mathbf{e}}(S)$
of $S$ is given by cut points $\mathbf{t} = (t_1, \dots, t_k)$, integers with $1 < t_1 < t_2 < \dots < t_k \le \ell$,
and experts $\mathbf{e} = (e_0, e_1, \dots, e_k)$ with $1 \le e_i \le n$ and $e_i \ne e_{i+1}$ for $0 \le i < k$. Setting
$t_0 = 1$ and $t_{k+1} = \ell + 1$, the cut points split the trials into the $k + 1$ consecutive blocks
$[t_i..t_{i+1})$, $i = 0, \dots, k$, and $e_i$ is the expert assigned to block $i$. The loss of the $k$-partition is the
total loss of the assigned experts on their blocks,

$$
L(\mathcal{P}_{\ell,n,k,\mathbf{t},\mathbf{e}}(S)) = \sum_{i=0}^k L([t_i..t_{i+1}), e_i),
$$

a sum in $[0, \infty]$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Herbster and M. K. Warmuth, "Tracking the Best Expert", Machine Learning 32(2) (1998), 151–178, Section 2 (examples, loss functions, segments and their losses, $k$-partitions and their loss, equation (1)), p. 155. <https://doi.org/10.1023/A:1007424614876>
