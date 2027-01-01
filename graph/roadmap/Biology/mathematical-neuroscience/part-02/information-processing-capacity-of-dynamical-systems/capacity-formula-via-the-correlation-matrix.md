# Capacity formula via the correlation matrix

This page asks how the capacity of a driven dynamical system to reconstruct a target function can be computed directly from recorded data. The data are time averages of products of state variables and of the target, so the optimal linear readout never has to be fitted explicitly.

**Setting.** A discrete-time dynamical system $X$ with evolution map $T$, $x(t) = T(x(t-1), u(t))$, is driven by i.i.d. inputs $u(t) \in U$ with law $p(u)$, after a long initialization. Only $N$ state variables (or observation functions) $x_1(t), \dots, x_N(t)$ are accessible. For a target function $z$ of the last $h$ inputs, $z(t) = z(u(t-h+1), \dots, u(t))$, consider linear readouts $\hat z(t) = \sum_{i=1}^N W_i x_i(t)$ (no bias term), with real weights $W = (W_1, \dots, W_N)$, fitted on $T \ge 1$ recorded steps $t = 1, \dots, T$.

Here $\langle\cdot\rangle_T$ is the time average over the record, $\langle f\rangle_T = \frac{1}{T}\sum_{t=1}^T f(t)$. The recorded target is assumed not to vanish throughout the record, so that its energy is positive, $\langle z^2\rangle_T > 0$. Under that assumption, the capacity of $X$ to reconstruct $z$ is $C_T[X, z] = 1 - \frac{\min_W \langle (\hat z - z)^2\rangle_T}{\langle z^2\rangle_T}$.

The quantities $\langle z\,x_i\rangle_T$ and $\langle x_j\,z\rangle_T$ are the time averages of $z(t)x_i(t)$ and $x_j(t)z(t)$. The symbol $\langle x x^{\mathsf T}\rangle_T$ denotes the $N \times N$ matrix with entries $\langle x_ix_j\rangle_T$, and $\big(\langle x x^{\mathsf T}\rangle_T^{-1}\big)_{ij}$ is the $(i,j)$ entry of its inverse. When that matrix is singular, its pseudo-inverse replaces the inverse. The pseudo-inverse is zero on the matrix's kernel and equals its inverse on the complementary subspace.

**Proposition.** For any target function $z$ with $\langle z^2\rangle_T > 0$ and any recorded data $x(t)$, $t = 1, \dots, T$, $C_T[X, z] = \frac{\sum_{i,j}\langle z\,x_i\rangle_T\,\big(\langle x x^{\mathsf T}\rangle_T^{-1}\big)_{ij}\,\langle x_j\,z\rangle_T}{\langle z^2\rangle_T}$, with the pseudo-inverse if $\langle x_ix_j\rangle_T$ is singular.

## Sources

- J. Dambre, D. Verstraeten, B. Schrauwen and S. Massar, "Information processing capacity of dynamical systems", Scientific Reports 2 (2012) 514, Definition 1 and Proposition 2, <https://doi.org/10.1038/srep00514>, PMCID PMC3400147.
