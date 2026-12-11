# Safety closure and the strict assume–guarantee operator

The safety closure of a behavior property captures all behaviors whose finite prefixes remain consistent with the property, and the Abadi–Lamport strict assume–guarantee operator $E \xrightarrow{+} M$ specifies that a behavior $\sigma$ satisfies $M$ under $E$ and whenever $\sigma|_k$ is consistent with $E$, $\sigma|_{k+1}$ is consistent with $M$.

Let $\Sigma$ be a nonempty state space and let $\Sigma^\omega$ be the set of infinite state sequences $\sigma = (s_0, s_1, s_2, \dots)$. For $k \in \mathbb{N}$, write $\sigma|_k$ for the prefix of length $k$ (so $\sigma|_0 = \varepsilon$ is the empty prefix and $\sigma|_k = (s_0, \dots, s_{k-1})$ for $k \ge 1$; note that *Composing Specifications* indexes $\sigma|_m$ so that it ends with $s_m$, which shifts the index by one without changing the defined set). For any property $P \subseteq \Sigma^\omega$, let $\mathrm{Pref}(P) = \{\sigma|_k \mid \sigma \in P,\; k \in \mathbb{N}\}$ be its set of finite prefixes.

1. **Safety closure.** As in [machine closure and internal continuity](../auxiliary-variables-and-refinement-mappings/machine-closure-and-internal-continuity.md), the *safety closure* of $P \subseteq \Sigma^\omega$ is

$$
\mathcal{C}(P) = \{\sigma \in \Sigma^\omega \mid \forall k \in \mathbb{N},\; \sigma|_k \in \mathrm{Pref}(P)\}.
$$

A property $P$ is a *safety property* if $P = \mathcal{C}(P)$. It is *stutter-extendable* if for every nonempty finite prefix $\rho = (s_0, \dots, s_{k-1}) \in \mathrm{Pref}(P)$ ($k \ge 1$), the infinite stuttering extension $\rho \cdot s_{k-1}^\omega$ belongs to $P$ (which holds for every TLA state-machine safety specification $F \land \square [N]_v$).

2. **Strict assume–guarantee operator.** Given properties $E, M \subseteq \Sigma^\omega$, the Abadi–Lamport *strict assume–guarantee property* $E \xrightarrow{+} M \subseteq \Sigma^\omega$ is defined by

$$
\sigma \in (E \xrightarrow{+} M) \iff (\sigma \in E \implies \sigma \in M) \land \forall k \in \mathbb{N},\; \bigl(\sigma|_k \in \mathrm{Pref}(E) \implies \sigma|_{k+1} \in \mathrm{Pref}(M)\bigr).
$$

When $M = \mathcal{C}(M)$ is a safety property, the prefix quantification already enforces $\sigma \in E \implies \sigma \in M$, so the first conjunct is redundant. For nonempty $E$ (so $\varepsilon \in \mathrm{Pref}(E)$), the $k = 0$ clause requires $\sigma|_1 \in \mathrm{Pref}(M)$ unconditionally.

## Depends on

- [Machine closure, finite invisible nondeterminism and internal continuity](../auxiliary-variables-and-refinement-mappings/machine-closure-and-internal-continuity.md)

## Proof depends on

- [Machine closure, finite invisible nondeterminism and internal continuity](../auxiliary-variables-and-refinement-mappings/machine-closure-and-internal-continuity.md)

## Sources

- M. Abadi and L. Lamport, "Conjoining specifications", *ACM Transactions on Programming Languages and Systems* 17(3):507–535, 1995, Sections 2–3, <https://doi.org/10.1145/203095.201069>
- M. Abadi and L. Lamport, "Composing specifications", *ACM Transactions on Programming Languages and Systems* 15(1):73–132, 1993, Section 2, <https://doi.org/10.1145/151646.151649>
