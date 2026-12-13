# Nowak–May HIV antigenic diversity threshold theorem

This node covers the antigenic diversity threshold of M. A. Nowak and R. M. May (1991), proposed to explain the collapse of immune control during chronic HIV infection. Consider $n$ antigenically distinct viral strains with densities $v_1, \dots, v_n$, each stimulating its own strain-specific immune response $x_i$, together with a cross-reactive response $z$, while the total viral load impairs *every* immune response:

$$
\dot{v}_i = v_i\,(r_i - p x_i - s z), \qquad \dot{x}_i = k v_i - u v\, x_i, \qquad \dot{z} = k' v - u v\, z,
$$

where $v = \sum_{i=1}^n v_i$ is the total viral load, $r_i$ the replication rate of strain $i$, $p, s$ the killing rates and $k, k'$ the stimulation rates of the specific and cross-reactive responses, and $u$ the rate of immune impairment. At fixed viral densities the immune variables relax to $x_i = k v_i / (u v)$ and $z = k'/u$, so strain $i$ has net growth rate $r_i - p k v_i/(u v) - s k'/u$. With $n$ equally abundant strains of equal replication rate $r$, the virus grows if and only if $r > p k/(u n) + s k'/u$; summed over the strains, $\sum_i r_i > (p k + n\, s k')/u$. Nowak and May derived the resulting diversity threshold:

1. For equal replication rates $r_i = r$ with $u r > s k'$, the threshold is

    $$
    n_c = \frac{p k}{u r - s k'}
    $$

    ($p k/(u r)$ when $s = 0$): if $n > n_c$ the total viral load grows without bound, and if $n < n_c$ it tends to $0$. If $u r \le s k'$, the cross-reactive response alone controls the virus and $v \to 0$ for every $n$.

2. For unequal rates, $\sum_i (u r_i - s k') > p k$ makes the total viral load tend to infinity (from immune responses starting at most at their saturation levels, $\sum_i x_i(0) \le k/u$ and $z(0) \le k'/u$), while $n(u r_i - s k') < p k$ for every strain makes it tend to $0$. The two conditions coincide when all $r_i$ are equal. The sum form is a sharp threshold only while every strain persists, which holds when the $r_i$ are close.

Below the threshold the virus is cleared ($v \to 0$) rather than held at a positive equilibrium; once mutation pushes the diversity $n$ past $n_c$, the total viral load escapes.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the Nowak–May $n$-strain viral-immune ODE system with viral impairment of all immune responses ($-u v x_i$, $-u v z$).
2. Invariance and comparison analysis: the saturation bounds $\sum_i x_i \le k/u$ and $z \le k'/u$, and escape of the total viral load when $\sum_i r_i > (p k + n\, s k') / u$.
3. Control below the threshold: $v(t) \to 0$ when $n(u r_i - s k') < p k$ for every strain, and the equal-rate threshold $n_c = p k/(u r - s k')$.

## Sources

- M. A. Nowak and R. M. May, "Mathematical biology of HIV infections: antigenic variation and diversity threshold", *Mathematical Biosciences* 106 (1991), 1–21.
- M. A. Nowak, R. M. Anderson, A. R. McLean, T. F. W. Wolfs, J. Goudsmit, and R. M. May, "Antigenic diversity thresholds and the development of AIDS", *Science* 254 (1991), 963–969.
