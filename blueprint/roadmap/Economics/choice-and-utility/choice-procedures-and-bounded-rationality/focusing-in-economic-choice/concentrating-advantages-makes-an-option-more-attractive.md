# Concentrating advantages makes an option more attractive

Let $C$, $U$, $\Delta_k$, $g$ and $\tilde U$ be as in [focus-weighted utility](focus-weighted-utility.md): $C \subseteq \mathbb R^K$ is a finite nonempty set of options, $u_1, \dots, u_K$ are the attribute utilities, $\Delta_k(C) = \max_{c' \in C} u_k(c'_k) - \min_{c' \in C} u_k(c'_k)$, $g$ is strictly increasing, and $\tilde U(c, C) = \sum_{j=1}^K g(\Delta_j(C))\, u_j(c_j)$. The agent is *willing to choose* $c$ from $C$ when $c$ maximizes $\tilde U(\cdot, C)$ over $C$.

Fix distinct attributes $k \ne l$.

- Options $c^1, c^2 \in C$ *span the range of consumption utilities in $C$ in attribute $m$* if

    $$\min\{u_m(c^1_m), u_m(c^2_m)\} \le u_m(c_m) \le \max\{u_m(c^1_m), u_m(c^2_m)\}$$

    for every $c \in C$.

- An option $c^0 \in \mathbb R^K$ *combines the advantages of $c^1$ relative to $c^2$ in $k$ and $l$* if $u_k(c^1_k) > u_k(c^2_k)$, $u_l(c^1_l) > u_l(c^2_l)$,

    $$u_k(c^0_k) - u_k(c^2_k) = \big[u_k(c^1_k) - u_k(c^2_k)\big] + \big[u_l(c^1_l) - u_l(c^2_l)\big],$$

    $u_l(c^0_l) = u_l(c^2_l)$, and $u_j(c^0_j) = u_j(c^1_j)$ for every $j \ne k, l$.

**Proposition.** Suppose $c^1, c^2 \in C$ span the range of consumption utilities in $C$ in attributes $k$ and $l$, and $c^0$ combines the advantages of $c^1$ relative to $c^2$ in $k$ and $l$. Let $C' = (C \setminus \{c^1\}) \cup \{c^0\}$. If the agent is willing to choose $c^1$ from $C$, then $\tilde U(c^0, C') > \tilde U(c^3, C')$ for every $c^3 \in C' \setminus \{c^0\}$: she strictly prefers to choose $c^0$ from $C'$.

## Depends on

- [Focus-weighted utility](focus-weighted-utility.md)

## Proof depends on

None beyond the statement prerequisites. Write $x_j$ for $u_j(x_j)$. Spanning gives $\Delta_k(C) = c^1_k - c^2_k$ and $\Delta_l(C) = c^1_l - c^2_l$, both positive.

- *Ranges in $C'$.* In $k$, $c^0_k = c^1_k + \Delta_l(C)$ exceeds every value in $C$ and $c^2 \in C'$, so $\Delta_k(C') = \Delta_k(C) + \Delta_l(C)$. In $l$, every value in $C'$ lies in $[c^2_l, c^1_l]$, so $\Delta_l(C') \le \Delta_l(C)$. For $j \ne k, l$, the values in $j$ over $C'$ are those over $C$, because $c^0_j = c^1_j$, so $\Delta_j(C') = \Delta_j(C)$.
- *Comparison.* Since $c^0_k > c^1_k$, $c^0 \notin C$, so $C' \setminus \{c^0\} = C \setminus \{c^1\}$. Fix $c^3$ in it; spanning gives $c^3_k \le c^1_k$ and $c^3_l \ge c^2_l$. Then

    $$\tilde U(c^0, C') - \tilde U(c^3, C') = g(\Delta_k + \Delta_l)\big[(c^1_k - c^3_k) + (c^1_l - c^2_l)\big] + g(\Delta_l(C'))(c^2_l - c^3_l) + \sum_{j \ne k, l} g(\Delta_j)(c^1_j - c^3_j),$$

    with $\Delta_m = \Delta_m(C)$.

    - $g(\Delta_k + \Delta_l)(c^1_l - c^2_l) > g(\Delta_l)(c^1_l - c^2_l)$, since $g$ is strictly increasing, $\Delta_k > 0$ and $c^1_l - c^2_l > 0$.
    - $g(\Delta_l(C'))(c^2_l - c^3_l) \ge g(\Delta_l)(c^2_l - c^3_l)$, since $g(\Delta_l(C')) \le g(\Delta_l)$ and $c^2_l - c^3_l \le 0$.
    - $g(\Delta_k + \Delta_l)(c^1_k - c^3_k) \ge g(\Delta_k)(c^1_k - c^3_k)$, since $c^1_k - c^3_k \ge 0$.
    - Summing, the difference exceeds

        $$g(\Delta_k)(c^1_k - c^3_k) + g(\Delta_l)(c^1_l - c^3_l) + \sum_{j \ne k, l} g(\Delta_j)(c^1_j - c^3_j) = \tilde U(c^1, C) - \tilde U(c^3, C) \ge 0,$$

        the last because $c^1$ maximizes $\tilde U(\cdot, C)$ and $c^3 \in C$.

The proof uses only that $g$ is strictly increasing; unlike the page on Proposition 1, no positivity of $g$ is needed.

## Sources

- B. Kőszegi and A. Szeidl, "A model of focusing in economic choice", *Quarterly Journal of Economics* 128(1) (2013), 53–104, <https://doi.org/10.1093/qje/qjs049>, Section III.A: the definitions "combines the advantages of $c_1$ relative to $c_2$ in attributes $k$ and $l$" and "span the range of consumption utilities in $C$ in attribute $k$", and Proposition 2 (increasing concentration), p. 65; proof in Appendix D, pp. 99–100. The source's definition of combining is written with attribute utilities as on this page; its proof measures options in utility terms, as the page's proof does.
