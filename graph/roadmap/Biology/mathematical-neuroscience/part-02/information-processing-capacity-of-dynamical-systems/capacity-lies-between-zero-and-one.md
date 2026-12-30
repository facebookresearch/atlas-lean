# Capacity lies between zero and one

This page asks what range of values the capacity of a driven dynamical system can take, and when the capacity to reconstruct a target function from recorded data attains its largest value.

**Setting.** A discrete-time dynamical system $X$ with evolution map $T$, $x(t) = T(x(t-1), u(t))$, is driven by i.i.d. inputs $u(t) \in U$ with law $p(u)$, after a long initialization. Only $N$ state variables (or observation functions) $x_1(t), \dots, x_N(t)$ are accessible. For a target function $z$ of the last $h$ inputs, $z(t) = z(u(t-h+1), \dots, u(t))$, consider linear readouts $\hat z(t) = \sum_{i=1}^N W_i x_i(t)$ (no bias term), with real weights $W = (W_1, \dots, W_N)$, fitted on $T$ recorded steps $t = 1, \dots, T$.

The capacity of $X$ to reconstruct $z$ is $C_T[X, z] = 1 - \frac{\min_W \langle (\hat z - z)^2\rangle_T}{\langle z^2\rangle_T}$, where $\langle\cdot\rangle_T$ is the time average over the record, $\langle f\rangle_T = \frac{1}{T}\sum_{t=1}^T f(t)$. Below, $C_T$ abbreviates $C_T[X,z]$.

**Proposition.** For any target function $z$ and any recorded data, $0 \le C_T[X,z] \le 1$, with $C_T = 1$ iff $z$ is exactly a linear combination of the $x_i(t)$.

## Sources

- J. Dambre, D. Verstraeten, B. Schrauwen and S. Massar, "Information processing capacity of dynamical systems", Scientific Reports 2 (2012) 514, Definition 1 and Proposition 3, <https://doi.org/10.1038/srep00514>, PMCID PMC3400147.
