# Total capacity equals N under fading memory

This page asks how much a driven dynamical system with fading memory and linearly independent observed variables can compute in total. Total capacity is measured by adding its capacities over a growing orthogonal family of functions of the input history, and the family eventually becomes complete.

**Setting.** A discrete-time dynamical system $X$ with evolution map $T$, $x(t) = T(x(t-1), u(t))$, is driven by i.i.d. inputs $u(t) \in U$ with law $p(u)$, after a long initialization. Only $N$ state variables (or observation functions) $x_1(t), \dots, x_N(t)$ are accessible. For a target function $z$ of the last $h$ inputs, $z(t) = z(u(t-h+1), \dots, u(t))$, consider linear readouts $\hat z(t) = \sum_{i=1}^N W_i x_i(t)$ (no bias term), with real weights $W = (W_1, \dots, W_N)$, fitted on $T$ recorded steps $t = 1, \dots, T$.

The capacity of $X$ to reconstruct $z$ is $C_T[X, z] = 1 - \frac{\min_W \langle (\hat z - z)^2\rangle_T}{\langle z^2\rangle_T}$, where $\langle\cdot\rangle_T$ is the time average over the record, $\langle f\rangle_T = \frac{1}{T}\sum_{t=1}^T f(t)$; $C[X,z]$ is its limit as $T \to \infty$. For a function $y$ of the whole input history, the target is $y(t) = y(\dots, u(t-1), u(t))$, and $C[X, y]$ is defined in the same way.

The space $L^2(p^{\otimes h})$ is the Hilbert space of real functions $f$ of $h$ inputs with $\mathbb{E}[f^2] < \infty$. Here $\mathbb{E}$ is the expectation over independent inputs, each with law $p$, and the inner product is $\langle f, g\rangle = \mathbb{E}[fg]$. A function of the last $h$ inputs is regarded as a function of the whole input history.

The Hilbert space of fading-memory functions of the input history consists of limits of sequences $x_h \in L^2(p^{\otimes h})$, $h = 1, 2, \dots$, that are Cauchy: for every $\epsilon > 0$ there is an $h_0$ with $\mathbb{E}[(x_h - x_{h'})^2] < \epsilon$ for all $h, h' > h_0$. Its scalar product is $\langle x, x'\rangle = \lim_{h\to\infty}\mathbb{E}[x_h x'_h]$ for any such sequences with $x_h \to x$ and $x'_h \to x'$.

The correlation matrix $\mathbb{E}[x_ix_j]$ is the $N \times N$ matrix of these scalar products of the $x_i$. Functions $y_l$ are orthogonal if $\mathbb{E}[y_ly_{l'}] = 0$ for $l \ne l'$. An orthogonal system is complete when its finite linear combinations are dense in the space. The family is increasing when $Y_L \subseteq Y_{L'}$ for $L' \ge L$. The target functions are the $y_l$, and finite fourth moments mean $\mathbb{E}[x_i^4] < \infty$ and $\mathbb{E}[y_l^4] < \infty$.

**Theorem.** Suppose the system has fading memory (each $x_i(t)$ is approximated arbitrarily well, uniformly in the initial state, by functions of the last $h$ inputs for large $h$, so that $x_i$ is an element of the Hilbert space of fading-memory functions of the input history), the $x_i$ and the target functions have finite fourth moments, and the correlation matrix $\mathbb{E}[x_ix_j]$ has rank $N$. If $Y_L = \{y_1, \dots, y_L\}$ is an increasing family of orthogonal functions that becomes a complete orthogonal system of that Hilbert space as $L \to \infty$, then $\lim_{L\to\infty}\sum_{l=1}^L C[X, y_l] = N$.

## Expansion

In the limit, $C[X, z]$ is the squared norm of the orthogonal projection of $z/\|z\|$ onto the $N$-dimensional span of $x_1, \dots, x_N$ in $L^2$. For an orthonormal family $\{y_l\}$ the sum of the squared projections is the squared Hilbert–Schmidt norm of the projection restricted to their span, which is at most the rank $N$; completeness of the family and linear independence of the $x_i$ make it exactly $N$. Hence every fading-memory system with $N$ linearly independent observed variables has the same total capacity: different systems differ only in how they distribute it over memory of past inputs (linear functions of delayed inputs) and nonlinear computation (higher-degree polynomials, e.g. products of Legendre polynomials for uniform inputs), which exposes a memory–nonlinearity trade-off; noise reduces the total below $N$.

## Sources

- J. Dambre, D. Verstraeten, B. Schrauwen and S. Massar, "Information processing capacity of dynamical systems", Scientific Reports 2 (2012) 514, Theorem 7, <https://doi.org/10.1038/srep00514>, PMCID PMC3400147.
