# Pyramus-Thisbe rules and river databases

Definitions of the linear rule set $T_{\mathrm{myth}}$, the river databases $\mathrm{River}_\kappa$, and local correctness and correctness of a river with respect to a Conway function.

**The rule set $T_{\mathrm{myth}}$ and query schema.** Let $\Sigma_{\mathrm{myth}}$ consist of binary relation symbols $\mathrm{Encounter}$, $\mathrm{Pyramus}$, $\mathrm{Thisbe}$ and $\mathrm{Channel}$, a unary relation symbol $\mathrm{Mouth}$, and a $5$-ary auxiliary relation symbol $M$, and set $\Sigma_Q = \{\mathrm{Encounter}, \mathrm{Pyramus}, \mathrm{Thisbe}, \mathrm{Channel}, \mathrm{Mouth}\}$. Define the set $T_{\mathrm{myth}}$ of three linear [tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md) by

$$
\begin{aligned}
\mathrm{Encounter}(p, t) &\to \exists p'\,\exists c\,\exists t'\, M(p, p', c, t', t), \\
M(p, p', c, t', t) &\to \exists p''\,\exists c'\,\exists t''\, M(p', p'', c', t'', t'), \\
M(p, p', c, t', t) &\to \mathrm{Pyramus}(p, p') \wedge \mathrm{Thisbe}(t, t') \wedge \mathrm{Channel}(c, p') \wedge \mathrm{Channel}(c, t').
\end{aligned}
$$

**River databases.** Let $\kappa = \langle [p_1, \dots, p_n], [t_1, \dots, t_n] \rangle$ be a pair of sequences of positive integers of the same length $n \ge 1$. The $\Sigma_Q$-database $\mathrm{River}_\kappa$ is defined over three disjoint classes of constants: two *eternities* $e_1, e_2$, one *channel* constant $c$, and a finite set of *worldly* constants comprising $n + 1$ *bridges* $b_0, b_1, \dots, b_n$ together with pairwise disjoint sets of internal non-bridge constants, namely $p_i - 1$ constants for each $1 \le i \le n$ on a $\mathrm{Pyramus}$-path and $t_i - 1$ constants for each $1 \le i \le n$ on a $\mathrm{Thisbe}$-path. Its facts are:

- for each $1 \le i \le n$, a directed $\mathrm{Pyramus}$-path of length $p_i$ from $b_i$ to $b_{i-1}$ through its $p_i - 1$ internal constants, and a directed $\mathrm{Thisbe}$-path of length $t_i$ from $b_i$ to $b_{i-1}$ through its $t_i - 1$ internal constants;
- $\mathrm{Thisbe}(a, e_1)$ for each non-bridge constant $a$ on a $\mathrm{Thisbe}$-path, $\mathrm{Pyramus}(a, e_2)$ for each non-bridge constant $a$ on a $\mathrm{Pyramus}$-path, and $\mathrm{Thisbe}(b_j, e_2)$ and $\mathrm{Pyramus}(b_j, e_1)$ for each bridge $b_j$ ($0 \le j \le n$);
- $\mathrm{Pyramus}(e_r, e_r)$, $\mathrm{Thisbe}(e_r, e_r)$ and $\mathrm{Channel}(e_r, e_r)$ for $r \in \{1, 2\}$;
- $\mathrm{Channel}(c, a)$ for every worldly constant $a$;
- $\mathrm{Encounter}(b_n, b_{n-1})$ and $\mathrm{Mouth}(b_0)$.

**Local correctness and correctness.** Let $F$ be a [Conway function](../../../../TheoryOfComputation/computability/generalized-collatz-problem/conway-functions.md). A pair $\kappa = \langle [p_1, \dots, p_n], [t_1, \dots, t_n] \rangle$ of positive-integer sequences of length $n \ge 1$ (or the database $\mathrm{River}_\kappa$) is *locally correct* with respect to $F$ if $p_1 = 2$, $p_n = 1$, and $F(p_i) = t_i$ for every $1 \le i \le n$. It is *correct* with respect to $F$ if it is locally correct and satisfies $t_i = p_{i+1}$ for every $1 \le i < n$.

## Depends on

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)
- [Conway functions](../../../../TheoryOfComputation/computability/generalized-collatz-problem/conway-functions.md)

## Proof depends on

None.

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 4.1 (p. 198, $T_{\mathrm{myth}}$ and $\mathrm{River}_\kappa$) and Section 4.3 (p. 199, local correctness and correctness); also read in the full version arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Sections 4.1 and 4.3.
