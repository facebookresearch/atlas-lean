# Zero total cost characterizes exact training-data fit

Consider a feedforward training instance with $m$ output neurons, a finite rational training set $D$, and weights and biases satisfying the instance's restrictions on inactive edges and neurons. For $d\in D$, let $y_d\in\mathbb R^m$ be the network output and $t_d\in\mathbb R^m$ the prescribed output, in the same order. Suppose the cost $c$ is nonnegative on all pairs of output tuples and is *honest*: $c(y,t)=0$ if and only if $y=t$.

With equality as the comparison and zero as the threshold, the condition on total cost is equivalent to exact fit at every data point:

$$
\sum_{d\in D}c(y_d,t_d)=0
\quad\Longleftrightarrow\quad
\forall d\in D,\; y_d=t_d.
$$

## Depends on

- [The neural network training problem](../neural-network-training-problem.md)

## Proof depends on

A finite sum of nonnegative real numbers vanishes if and only if every summand vanishes.

## Sources

- T. Hankala, M. Hannula, J. Kontinen and J. Virtema, [Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions](https://ojs.aaai.org/index.php/AAAI/article/download/29118/30114), AAAI 2024, p. 12281, paragraph after Definition 13 and (4).
