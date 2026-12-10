# Positive cone invariance of the rate equation

This page concerns the rate equation of multiplicatively interacting point processes. This is the deterministic system that approximates the expected firing rates of a network of neurons with multiplicative couplings. The page asks whether solutions that start with nonnegative rates keep nonnegative rates at all later times.

**Setting.** Let $A$ index neurons and let $W = (w_{aa'})$ be a positive coupling matrix. Neuron $a$ fires as a Cox process with rate $\lambda_a(t) = \lambda_a(0)\exp\bigl(\sum_{a' \in A} N_{a'}(t^-)\log w_{aa'}\bigr)$, where $N_{a'}(t)$ counts the spikes of neuron $a'$ up to time $t$. Write $\ell_{aa'} = \log w_{aa'}$. Following the source, the rate equation is *defined* as the Lotka–Volterra-type system

$$
\dot y_a = y_a \sum_{a' \in A} \ell_{aa'}\, y_{a'}, \qquad y_a(0) = \mathbb{E}\lambda_a(0),
$$

for approximate expected rates $y_a(t)$. It comes from the equation for the expected rates $\mathbb{E}\lambda_a$ when $w_{aa'} - 1$ is replaced with $\ell_{aa'}$ and covariances are neglected.

The positive cone of $\mathbb{R}^{|A|}$ is the set $C = \{x \in \mathbb{R}^{|A|} : x_a \ge 0 \text{ for all } a \in A\}$. A set is invariant under the rate equation when every solution that starts in it stays in it at all later times.

**Proposition.** The positive cone of $\mathbb{R}^{|A|}$ is invariant under the rate equation.

## Proof sketch

The rate equation has the replicator or Lotka–Volterra form, so its faces $\{y_a = 0\}$ are invariant. Whenever $y_a = 0$, the right-hand side gives $\dot y_a = 0$. So no solution can leave the positive cone through its boundary.

## Sources

- Stefano Cardanobile and Stefan Rotter, "Multiplicatively interacting point processes and applications to neural modeling", *Journal of Computational Neuroscience* 28 (2010), 267–284, <https://doi.org/10.1007/s10827-009-0204-0>. Preprint version: arXiv:0904.1505v3 (2009), Proposition 4.4 (Section 4.1), <https://doi.org/10.48550/arXiv.0904.1505>.
