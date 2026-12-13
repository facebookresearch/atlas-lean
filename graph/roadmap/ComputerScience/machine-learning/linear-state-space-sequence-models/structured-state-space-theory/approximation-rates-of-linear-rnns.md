# Approximation rates of linear RNNs

Linear RNNs of width $m$ approximate a family of linear functionals at the rate $m^{-\alpha}$ when its step responses are smooth and their derivatives decay exponentially.

Let $\{H_t : t \in \mathbb R\}$ be a family of [continuous linear, causal, regular and time-homogeneous functionals](causal-time-homogeneous-linear-functionals-on-signals.md) on $\mathcal X = C_0(\mathbb R, \mathbb R^d)$, with kernel $\rho = (\rho_1, \ldots, \rho_d)$ from the [kernel representation](kernel-representation-of-causal-time-homogeneous-functionals.md). For $i = 1, \ldots, d$, let $y_i(t) = \int_0^t \rho_i(s) \, ds$ for $t \ge 0$ and $y_i(t) = 0$ for $t < 0$. This $y_i$ is the response of the family to the unit step along the $i$-th standard basis vector of $\mathbb R^d$.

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

- [Jackson's theorem for $k$ times continuously differentiable functions](../../../../Analysis/approximation-theory/jackson-theorem-for-differentiable-functions.md)

## Proof outline

Each $\rho_i$ is transformed by $q_i(s) = \rho_i\big(-(\alpha + 1)\beta^{-1} \log s\big)/s$ on $(0, 1]$; $q_i$ is $\alpha$ times continuously differentiable on $[0, 1]$ with derivatives bounded by a multiple of $\gamma$, and Jackson's theorem approximates it uniformly by a polynomial of degree $m - 1$. Undoing the substitution gives a width-$m$ linear RNN with diagonal state matrix.

## Remarks

The source's claims beyond the statement above. "Consider the example $\rho(t) \in C^{(1)}(\mathbb R)$ and $\rho(t) \sim t^{-(1+\omega)}$ as $t \to +\infty$. Here $\omega > 0$ indicates the decay rate of the memory effects in our target functional family $\{H_t\}$. The smaller its value, the slower the decay and the longer the system memory. Notice that $y^{(1)}(t) = \rho(t)$ and in this case there exists no $\beta > 0$ making [the first decay condition of the theorem above] true, and no rate estimate can be deduced from it." (§4.3, (33) and the text after it, p. 13). After truncating the kernel at a time $T$ and applying the theorem, the source obtains "$\sup_{t \in \mathbb R} \|H_t - \hat H_t\| \le C\big(T^{-\omega} + \frac{\omega}{m} T^{1-\omega}\big)$" ((38), p. 14) and writes: "In order to achieve an error tolerance $\epsilon$, we require $T \sim \epsilon^{-1/\omega}$ according to the first term above, and then according to second term, we have $m = O\big(\frac{\omega T^{1-\omega}}{\epsilon}\big) = O\big(\omega \epsilon^{-1/\omega}\big)$." and "When $\omega > 0$ is small, i.e. the system has long-term memory, the size of the RNN model required grows exponentially. This is akin to the curse of dimensionality, but this time on memory, which manifests itself even in the simplest linear settings." ((39) and the text around it, p. 14).

## Sources

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: the step responses (24), p. 12, and their kernel form (32), p. 13, and (62), p. 18; Theorem 10 with the decay conditions (25) and (26), p. 12, and its proof, pp. 18–20; §4.3 (the curse of memory), (33)–(39), pp. 13–14.
