# $k$-partitions of a trial sequence and their loss

Consider prediction with expert advice by $n$ experts on the unit interval: a sequence of examples
$S = ((x_1, y_1), \dots, (x_\ell, y_\ell))$ of length $\ell$, where $x_t = (x_{t,1}, \dots, x_{t,n}) \in [0, 1]^n$ holds
the predictions of the experts on trial $t$ and $y_t \in [0, 1]$ is its outcome, and a loss function
$L : [0, 1] \times [0, 1] \to [0, \infty]$, under which expert $i$ incurs the loss $L(y_t, x_{t,i})$ on trial $t$. For
integers $1 \le t \le t' \le \ell + 1$, the segment $[t..t')$ is the set of trials $t, t + 1, \dots, t' - 1$, and the
loss of expert $i$ on it is

$$
L([t..t'), i) = \sum_{s=t}^{t'-1} L(y_s, x_{s,i}).
$$

A *$k$-partition* $\mathcal{P}_{\ell,n,k,\mathbf{t},\mathbf{e}}(S)$ of $S$ consists of positive integers $\ell$, $n$ and
$k$ with $k < \ell$, a tuple $\mathbf{t} = (t_1, \dots, t_k)$ of integers with $1 < t_1 < t_2 < \dots < t_k \le \ell$,
and a tuple $\mathbf{e} = (e_0, e_1, \dots, e_k)$ of experts with $1 \le e_i \le n$ and $e_i \ne e_{i+1}$ for
$0 \le i < k$. With $t_0 = 1$ and $t_{k+1} = \ell + 1$, the tuple $\mathbf{t}$ divides $S$ into the $k + 1$ segments
$[t_0..t_1), [t_1..t_2), \dots, [t_k..t_{k+1})$, and the expert $e_i$ is associated with the $i$th segment
$[t_i..t_{i+1})$. The loss of the $k$-partition is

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
