# Capacity bound by the number of state variables

This page asks how much a driven dynamical system, observed through finitely many state variables and read out linearly, can compute in total. Its total capacity is measured by adding its capacities for a family of mutually orthogonal functions of its recent inputs.

**Setting.** A discrete-time dynamical system $X$ with evolution map $T$, $x(t) = T(x(t-1), u(t))$, is driven by i.i.d. inputs $u(t) \in U$ with law $p(u)$, after a long initialization. Only $N$ state variables (or observation functions) $x_1(t), \dots, x_N(t)$ are accessible. For a target function $z$ of the last $h$ inputs, $z(t) = z(u(t-h+1), \dots, u(t))$, consider linear readouts $\hat z(t) = \sum_{i=1}^N W_i x_i(t)$ (no bias term), with real weights $W = (W_1, \dots, W_N)$, fitted on $T$ recorded steps $t = 1, \dots, T$.

The capacity of $X$ to reconstruct $z$ is $C_T[X, z] = 1 - \frac{\min_W \langle (\hat z - z)^2\rangle_T}{\langle z^2\rangle_T}$, where $\langle\cdot\rangle_T$ is the time average over the record, $\langle f\rangle_T = \frac{1}{T}\sum_{t=1}^T f(t)$; $C[X,z]$ is its limit as $T \to \infty$.

The space $L^2(p^{\otimes h})$ is the Hilbert space of real functions $f$ on sequences of $h$ inputs with $\mathbb{E}[f^2] < \infty$. Here $\mathbb{E}$ is the expectation over $h$ independent inputs, each with law $p$; this product law is $p^{\otimes h}$. The inner product is $\langle f, g\rangle = \mathbb{E}[fg]$. Functions $y_1, \dots, y_L$ are orthogonal if $\mathbb{E}[y_l y_{l'}] = 0$ for $l \ne l'$. A function $y_l$ has a finite fourth moment if $\mathbb{E}[y_l^4] < \infty$. Each $y_l$ serves as a target function, $y_l(t) = y_l(u(t-h+1), \dots, u(t))$.

**Theorem.** Let $y_1, \dots, y_L$ be orthogonal functions in $L^2(p^{\otimes h})$ with finite fourth moments. Then, as $T \to \infty$, $\sum_{l=1}^L C[X, y_l] \le N$, independently of $h$, $L$ and the chosen family.

## Expansion

In the limit, $C[X, z]$ is the squared norm of the orthogonal projection of $z/\|z\|$ onto the $N$-dimensional span of $x_1, \dots, x_N$ in $L^2$. For an orthonormal family $\{y_l\}$ the sum of the squared projections is the squared Hilbert–Schmidt norm of the projection restricted to their span, which is at most the rank $N$.

## Sources

- J. Dambre, D. Verstraeten, B. Schrauwen and S. Massar, "Information processing capacity of dynamical systems", Scientific Reports 2 (2012) 514, Theorem 4, <https://doi.org/10.1038/srep00514>, PMCID PMC3400147.
