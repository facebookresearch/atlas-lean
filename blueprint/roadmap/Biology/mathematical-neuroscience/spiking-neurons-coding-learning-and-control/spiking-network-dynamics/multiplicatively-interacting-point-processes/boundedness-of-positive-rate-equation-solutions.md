# Boundedness of positive rate equation solutions

This page concerns the long-time size of the solutions of the rate equation of multiplicatively interacting point processes, with constant-rate Poisson inputs separated from the recurrent population. It asks under which condition on the recurrent couplings the solutions with nonnegative rates stay bounded.

**Setting.** Let $A$ index neurons and let $W = (w_{aa'})$ be a positive coupling matrix. Neuron $a$ fires as a Cox process with rate $\lambda_a(t) = \lambda_a(0)\exp\bigl(\sum_{a' \in A} N_{a'}(t^-)\log w_{aa'}\bigr)$, where $N_{a'}(t)$ counts the spikes of neuron $a'$ up to time $t$. Write $\ell_{aa'} = \log w_{aa'}$ and $\mathcal{L} = (\ell_{aa'})$. Following the source, the rate equation is *defined* as the Lotka–Volterra-type system

$$
\dot y_a = y_a \sum_{a' \in A} \ell_{aa'}\, y_{a'}, \qquad y_a(0) = \mathbb{E}\lambda_a(0),
$$

for approximate expected rates $y_a(t)$. It comes from the equation for the expected rates $\mathbb{E}\lambda_a$ when $w_{aa'} - 1$ is replaced with $\ell_{aa'}$ and covariances are neglected.

Separating constant-rate Poisson inputs $P \subset A$ from the recurrent population $R$ of the other units gives $\dot y_r = y_r\bigl((\mathcal{L}_R y)_r + (\mathcal{L}_P i)_r\bigr)$ for $r \in R$. The inputs have $\ell_{pa'} = 0$ for all $a' \in A$ and constant rates $i_p = y_p(0)$. Here $y = (y_r)_{r \in R}$ and $i = (i_p)_{p \in P}$. The matrix $\mathcal{L}_R = (\ell_{rs})_{r, s \in R}$ is the principal submatrix of $\mathcal{L}$ on $R$. The matrix $\mathcal{L}_P = (\ell_{rp})_{r \in R,\, p \in P}$ is the block of $\mathcal{L}$ that couples the inputs to the recurrent units.

The matrix $\mathcal{L}_R$ is negative definite when $x \cdot \mathcal{L}_R x < 0$ for every nonzero $x \in \mathbb{R}^{|R|}$. A positive solution is a solution of the rate equation whose coordinates are all nonnegative.

**Proposition.** If $\mathcal{L}_R$ is negative definite, then all positive solutions are bounded.

## Proof sketch

Boundedness follows from the energy $z = \sum_a y_a$. It satisfies $\dot z = \mathcal{L}_R y \cdot y + e \cdot y$ for a vector $e$ built from the inputs, namely $e = \mathcal{L}_P i$. This is negative for large $\|y\|$ when $\mathcal{L}_R$ is negative definite. Because $z \ge 0$ on a positive solution, $z$ cannot grow without bound, so every $y_a$ is bounded.

## Sources

- Stefano Cardanobile and Stefan Rotter, "Multiplicatively interacting point processes and applications to neural modeling", *Journal of Computational Neuroscience* 28 (2010), 267–284, <https://doi.org/10.1007/s10827-009-0204-0>. Preprint version: arXiv:0904.1505v3 (2009), Proposition 4.7 (Section 4.1), <https://doi.org/10.48550/arXiv.0904.1505>.
