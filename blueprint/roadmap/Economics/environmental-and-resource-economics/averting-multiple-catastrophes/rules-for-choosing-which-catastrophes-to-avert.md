# Rules for choosing which catastrophes to avert

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), with $\eta > 1$ and $\delta - \kappa(1-\eta) > 0$, call a set $S \subseteq \{1, \dots, N\}$ of catastrophe types *optimal* if it maximizes $V(S) = (1 + \sum_{i \in S} B_i)/\prod_{i \in S}(1 + K_i)$, with $V(\varnothing) = 1$; by [the theorem on which catastrophes to avert](which-catastrophes-to-avert.md) these are exactly the sets that maximize welfare net of taxes. Recall that $B_i > K_i$ exactly when $w_i > \tau_i$.

**Theorem.**

1. *Do no harm.* If $w_i \le \tau_i$, then $V(S \cup \{i\}) \le V(S)$ for every set $S$ not containing $i$. Hence, whenever $S$ is optimal, so is $S \setminus \{i\}$.
2. If $w_i > \tau_i$ for some $i$, then every optimal set is nonempty, though it need not contain $i$.
3. If $S$ is optimal, $i \in S$, $w_j > w_i$ and $\tau_j < \tau_i$, then $j \in S$.
4. If $w_i > \tau_i$, $w_i \ge w_j$ and $\tau_i \le \tau_j$ for every $j$, then some optimal set contains $i$.
5. Fix numbers $w_1, \dots, w_N \in [0, 1)$ and $\tau_1, \dots, \tau_N \in (0, 1)$ with $w_i > \tau_i$ for at least one $i$, and for $\eta > 1$ let $V_\eta$ denote $V$ with $B_i = (1 - w_i)^{1-\eta} - 1$ and $K_i = (1 - \tau_i)^{1-\eta} - 1$. Then there is $\bar\eta$ such that for every $\eta > \bar\eta$ the maximizers of $V_\eta$ are exactly the sets $\{k\}$ where $k$ maximizes $r_k = (1 - \tau_k)/(1 - w_k)$, equivalently $(1 + B_k)/(1 + K_k)$.

Part 5 is a statement about $V_\eta$ with the pairs $(\tau_i, w_i)$ held fixed as $\eta$ varies, as in the source; in the model itself $w_i$ also depends on $\eta$. The assumption $\tau_i > 0$ is the one the source's proof makes ($1 - \tau_i < 1$): with a costless type the conclusion of part 5 can fail. Parts 1 and 4 are weaker than the source's wording, to allow ties: the source says that a project with $w_i \le \tau_i$ should never be implemented and that a project with $w_i > \tau_i$ and both the highest benefit and the lowest cost should be averted, while its argument shows only the weak inequalities used here.

**Proof.** 1. If $B_i \le K_i$ and $i \notin S$, then $1 + B_i + \sum_{s \in S} B_s \le (1 + B_i)(1 + \sum_{s \in S} B_s)$ because all $B_s \ge 0$, so $V(S \cup \{i\}) \le \frac{1 + B_i}{1 + K_i} V(S) \le V(S)$. If $S$ is optimal and contains $i$, apply this to $S \setminus \{i\}$.

2. $V(\{i\}) = (1 + B_i)/(1 + K_i) > 1 = V(\varnothing)$, so $\varnothing$ is not optimal.

3. Here $B_j > B_i$ and $K_j < K_i$. If $j \notin S$, the set $S' = (S \setminus \{i\}) \cup \{j\}$ has a larger numerator and a smaller positive denominator than $S$, so $V(S') > V(S)$, contradicting optimality.

4. By part 2 an optimal set $S$ contains some $k$. If $i \notin S$, then $B_i \ge B_k$ and $K_i \le K_k$, so $S' = (S \setminus \{k\}) \cup \{i\}$ has $V(S') \ge V(S)$ and is optimal.

5. Put $\alpha_i = 1 - w_i \in (0, 1]$, $\beta_i = 1 - \tau_i \in (0, 1)$ and $m = \eta - 1 > 0$, so that

    $$
    V_\eta(S) = \big(1 - |S| + \sum_{i \in S} \alpha_i^{-m}\big) \prod_{i \in S} \beta_i^{m} > 0.
    $$

    For a nonempty $S$ let $a_S = \max_{i \in S} 1/\alpha_i \ge 1$. Since every $\alpha_i^{-m} \ge 1$, $a_S^m \le 1 - |S| + \sum_{i \in S} \alpha_i^{-m} \le |S|\, a_S^m$, so $g_m(S) = V_\eta(S)^{1/m}$ satisfies

    $$
    a_S \prod_{i \in S} \beta_i \le g_m(S) \le |S|^{1/m} a_S \prod_{i \in S}\beta_i
    $$

    and tends to $G(S) = a_S \prod_{i \in S} \beta_i$ as $m \to \infty$. For a singleton, $g_m(\{k\}) = \beta_k/\alpha_k = r_k$ exactly, and $g_m(\varnothing) = 1$. Let $r^\ast = \max_k r_k > 1$. If $|S| \ge 2$ and $k \in S$ attains $a_S$, then $G(S) = r_k \prod_{i \in S, i \ne k} \beta_i < r_k \le r^\ast$ because every $\beta_i < 1$; and $G(\{k\}) = r_k < r^\ast$ when $k$ is not a maximizer. As there are finitely many sets, there is $\varepsilon > 0$ with $G(S) < r^\ast - 2\varepsilon$ for every nonempty $S$ that is not a singleton of a maximizer, and also $1 < r^\ast - 2\varepsilon$. For all large $m$, therefore, $g_m(S) < r^\ast - \varepsilon$ for every such $S$ and for $\varnothing$, while $g_m(\{k\}) = r^\ast$ for every maximizer $k$. Since $V_\eta = g_m^m$ with $g_m > 0$, the maximizers of $V_\eta$ are exactly the singletons of maximizers of $r$.

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)
- [Which catastrophes to avert: benefits add, costs multiply](which-catastrophes-to-avert.md)

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section III.C: Result 3 with its proof and Result 4; Appendix B, proof of Result 4. The proof of part 5 given here replaces the source's limiting argument with explicit bounds.
