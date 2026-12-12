# Approximation rates of linear RNNs

Let $\{H_t : t \in \mathbb R\}$ be a family of [continuous linear, causal, regular and time-homogeneous functionals](causal-time-homogeneous-linear-functionals-on-signals.md) on $\mathcal X = C_0(\mathbb R, \mathbb R^d)$, with kernel $\rho = (\rho_1, \ldots, \rho_d)$ from the [kernel representation](kernel-representation-of-causal-time-homogeneous-functionals.md). For $i = 1, \ldots, d$, let $y_i(t) = \int_0^t \rho_i(s) \, ds$ for $t \ge 0$ and $y_i(t) = 0$ for $t < 0$. This is the source's response $y_i(t) = H_t(\mathbf e_i)$ to the step signal $\mathbf e_{i,t} = e_i \mathbf 1_{\{t \ge 0\}}$ along the $i$-th standard basis vector $e_i$, which is not in $\mathcal X$ and is evaluated through the kernel.

Suppose there are constants $\alpha \in \mathbb N_+$ and $\beta, \gamma > 0$ such that, for $i = 1, \ldots, d$, $y_i$ is $\alpha + 1$ times continuously differentiable on $\mathbb R$ and, for $k = 1, \ldots, \alpha + 1$,

$$
e^{\beta t} y_i^{(k)}(t) \to 0 \ \text{ as } t \to +\infty, \qquad \sup_{t \ge 0} \frac{|e^{\beta t} y_i^{(k)}(t)|}{\beta^k} \le \gamma .
$$

Then there is a constant $C(\alpha) > 0$, depending only on $\alpha$, such that for every $m \in \mathbb N_+$ there is a family $\{\hat H_t : t \in \mathbb R\}$ in the [width-$m$ linear RNN hypothesis space](linear-rnn-functionals.md) $\hat{\mathcal H}_m$ with

$$
\sup_{t \in \mathbb R} \|H_t - \hat H_t\| = \sup_{t \in \mathbb R} \ \sup_{\|x\|_{\mathcal X} \le 1} |H_t(x) - \hat H_t(x)| \le \frac{C(\alpha) \gamma d}{\beta m^\alpha} .
$$

## Depends on

- [Continuous linear, causal, regular and time-homogeneous functionals on signals](causal-time-homogeneous-linear-functionals-on-signals.md)
- [Kernel representation of causal time-homogeneous linear functionals](kernel-representation-of-causal-time-homogeneous-functionals.md)
- [Linear continuous-time RNN functionals](linear-rnn-functionals.md)

## Proof depends on

None.

## Expansion

The source transforms each $\rho_i$ by $q_i(s) = \rho_i\big(-(\alpha + 1)\beta^{-1} \log s\big)/s$ on $(0, 1]$, shows that $q_i$ is $\alpha$ times continuously differentiable on $[0, 1]$ with derivatives bounded by a multiple of $\gamma$, and approximates $q_i$ uniformly by a polynomial of degree $m - 1$ through Jackson's theorem (D. Jackson, *The Theory of Approximation*, 1930, as the source cites it); undoing the substitution gives a width-$m$ linear RNN with diagonal state matrix. A page for Jackson's direct theorem on polynomial approximation of differentiable functions on a compact interval, from a source that settles it, is the missing proof prerequisite.

## Remarks

The source's claims beyond the statement above. "Consider the example ρ(t) ∈ C^(1)(R) and ρ(t) ∼ t^−(1+ω) as t → +∞. Here ω > 0 indicates the decay rate of the memory effects in our target functional family {H_t}. The smaller its value, the slower the decay and the longer the system memory. Notice that y^(1)(t) = ρ(t) and in this case there exists no β > 0 making (25) true, and no rate estimate can be deduced from it." (§4.3, p. 13). After truncating the kernel in time and applying the theorem: "In order to achieve an error tolerance ϵ, we require T ∼ ϵ^(−1/ω) according to the first term above, and then according to second term, we have m = O(ωT^(1−ω)/ϵ) = O(ωϵ^(−1/ω))." and "When ω > 0 is small, i.e. the system has long-term memory, the size of the RNN model required grows exponentially. This is akin to the curse of dimensionality, but this time on memory, which manifests itself even in the simplest linear settings." (§4.3, p. 14).

## Sources

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: the step responses (24), p. 12, and their kernel form (32), p. 13, and (62), p. 18; Theorem 10, p. 12, and its proof, pp. 18–20; §4.3 (the curse of memory), pp. 13–14.
