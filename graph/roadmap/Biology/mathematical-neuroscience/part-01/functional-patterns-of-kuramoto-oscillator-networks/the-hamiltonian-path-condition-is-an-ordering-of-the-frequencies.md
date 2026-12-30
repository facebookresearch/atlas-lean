# The Hamiltonian path condition is an ordering of the frequencies

Let $V$ and $E$ be finite sets, $B$ a real matrix with rows indexed by $V$ and columns indexed by $E$, and $x \in \mathbb R^E$. Write $B_{:,e}$ for the column of $e \in E$, and let $\bar B = B\,\mathrm{diag}(\mathrm{sign}(\sin x_e))$ be the [sign-adjusted matrix](../../coupled-oscillators/signed-incidence-matrix.md), whose column of $e$ is $\mathrm{sign}(\sin x_e)\,B_{:,e}$, with $\mathrm{sign}(0) = 0$.

A column of $\bar B$ with one entry $-1$, one entry $+1$ and zeros elsewhere is read as an arc from the row of its $-1$ entry to the row of its $+1$ entry. Suppose that these arcs contain a [directed Hamiltonian path](../../coupled-oscillators/is-incidence-hamiltonian-path.md) $v_0 \to v_1 \to \dots \to v_k$ through $e_1, \dots, e_k \in E$: the list $v_0, \dots, v_k$ contains every element of $V$ exactly once, and for $1 \le i \le k$ the column of $e_i$ in $\bar B$ is $+1$ at $v_i$, $-1$ at $v_{i-1}$ and $0$ elsewhere.

Let $\omega \in \mathbb R^V$ be natural frequencies, and let $\tilde\omega$ be the [centered natural frequencies](../../coupled-oscillators/centered-frequencies.md) $\tilde\omega_v = \omega_v - \frac{1}{|V|}\sum_{u \in V}\omega_u$. Then for every $i$ with $1 \le i \le k$,

$$\tilde\omega^{\top}B_{:,e_i}\,\sin x_{e_i} > 0 \quad\text{if and only if}\quad \omega_{v_{i-1}} < \omega_{v_i}.$$

So the condition holds on every arc of the path exactly when the natural frequencies increase along the path.

## Sources

- T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive networks", after conditions (ii.a)–(ii.b), <https://doi.org/10.1038/s41467-022-31733-2>, PMCID PMC9372149, which states it after relabeling the oscillators so that every arc $i \to j$ of the Hamiltonian path has $i < j$.
