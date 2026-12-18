# Cutoffs for Dye evidence

In [mechanisms with evidence](mechanisms-with-evidence-and-the-game-without-commitment.md), the model has *Dye evidence* if for each $i$ and $t_i$ either $E_i(t_i) = \{T_i\}$ or $E_i(t_i) = \{\{t_i\}, T_i\}$; let $T_i^0 = \{t_i : E_i(t_i) = \{T_i\}\}$. For a set $C(c) \subseteq T_i$ depending on $c \in \mathbb{R}$, say $c$ is a *cutoff* for $C$ if $C(c) \ne \varnothing$ and $c = \mathbb{E}[v_i(t_i) \mid t_i \in C(c)]$ under $\rho_i$. Then:

1. there is a unique cutoff $v_i^\ast$ for $C(c) = T_i^0 \cup \{t_i : v_i(t_i) \le c\}$;
2. if $T_i^+$ is nonempty, there is a unique cutoff $v_i^+$ for

    $$
    (T_i^+ \cap T_i^0) \cup \{t_i \in T_i^+ \setminus T_i^0 : v_i(t_i) \le c\};
    $$

    if $T_i^-$ is nonempty, there is a unique cutoff $v_i^-$ for

    $$
    (T_i^- \cap T_i^0) \cup \{t_i \in T_i^- \setminus T_i^0 : v_i(t_i) \ge c\};
    $$

    and if $T_i^0$ is nonempty, there is a unique cutoff, again written $v_i^\ast$, for

    $$
    T_i^0 \cup \{t_i \in T_i^- \setminus T_i^0 : v_i(t_i) \ge c\} \cup \{t_i \in T_i^+ \setminus T_i^0 : v_i(t_i) \le c\};
    $$

    under type-independent utility this is the cutoff of 1.

## Proof

Each set has the form

$$
C(c) = K \cup \{t \in U : v_i(t) \le c\} \cup \{t \in L : v_i(t) \ge c\}
$$

for disjoint $K, U, L \subseteq T_i$. As $\rho_i$ has full support, $c$ is a cutoff exactly when $C(c) \ne \varnothing$ and $h(c) = \sum_{t \in C(c)}\rho_i(t)(v_i(t) - c) = 0$. The function $h$ is continuous, since a type enters or leaves $C(c)$ only at $c = v_i(t)$, where its term vanishes, and it is strictly decreasing on every interval where $C(c) \ne \varnothing$, with slope $-\sum_{t \in C(c)}\rho_i(t)$. If $K \ne \varnothing$, then $C(c) \ne \varnothing$ for all $c$, and $h(c) \to +\infty$ as $c \to -\infty$ and $h(c) \to -\infty$ as $c \to +\infty$, so $h$ has exactly one zero. If $K = L = \varnothing$ and $U \ne \varnothing$, then $C(c) \ne \varnothing$ exactly for $c \ge m = \min_U v_i$, $h(m) = 0$ because every $t \in C(m)$ has $v_i(t) = m$, and $h$ is strictly decreasing on $[m, \infty)$, so $m$ is the unique cutoff; the case $K = U = \varnothing \ne L$ is symmetric. Item 1 takes $K = T_i^0$, $U = T_i \setminus T_i^0$, $L = \varnothing$; item 2 takes $(K, U, L)$ equal to $(T_i^+ \cap T_i^0, T_i^+ \setminus T_i^0, \varnothing)$, $(T_i^- \cap T_i^0, \varnothing, T_i^- \setminus T_i^0)$ and $(T_i^0, T_i^+ \setminus T_i^0, T_i^- \setminus T_i^0)$, which fall under the two cases. Under type-independent utility $T_i^- = \varnothing$ and the third set of item 2 is the set of item 1.

## Depends on

- [Mechanisms with evidence and the game without commitment](mechanisms-with-evidence-and-the-game-without-commitment.md)

## Proof depends on

None beyond the definitions linked under Depends on.

## Sources

- E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566, <https://doi.org/10.3982/ECTA14991>: Section 3.1, the definition of Dye evidence (p. 539), the cutoff equation of Theorem 2 (p. 540) and Lemma 1 (p. 542). This page states Lemma 1 when $T_i^+$, $T_i^-$ and, for the third cutoff, $T_i^0$ are nonempty, and makes explicit that a cutoff's conditioning event is nonempty.
