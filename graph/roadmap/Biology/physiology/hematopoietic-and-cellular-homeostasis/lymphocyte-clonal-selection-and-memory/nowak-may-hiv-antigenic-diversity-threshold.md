# Nowak–May HIV antigenic diversity threshold

This node covers the antigenic diversity threshold model of M. A. Nowak and R. M. May (1991) and Nowak et al. (1991), proposed to explain the collapse of immune control during chronic HIV infection. Consider $n$ antigenically distinct viral strains with densities $v_1, \dots, v_n$, each stimulating its own strain-specific immune response $x_i$, together with a cross-reactive response $z$, while the total viral load impairs *every* immune response:

$$
\dot{v}_i = v_i\,(r_i - p x_i - s z), \qquad \dot{x}_i = k v_i - u v\, x_i, \qquad \dot{z} = k' v - u v\, z,
$$

where $v = \sum_{i=1}^n v_i$ is the total viral load, $r_i$ the replication rate of strain $i$, $p, s$ the killing rates and $k, k'$ the stimulation rates of the specific and cross-reactive responses, and $u$ the rate of immune impairment. At fixed viral densities the immune variables relax to $x_i = k v_i / (u v)$ and $z = k'/u$, so strain $i$ has net growth rate $r_i - p k v_i/(u v) - s k'/u$.

1. *Equal replication rates.* When all $n$ strains share the replication rate $r_i = r$ with $u r > s k'$, the diversity threshold is

    $$
    n_c = \frac{p k}{u r - s k'}
    $$

    ($p k/(u r)$ when $s = 0$): below $n_c$ the immune response clears the virus ($v \to 0$), whereas once antigenic diversity $n$ exceeds $n_c$ immune control collapses and total viral load escapes. If $u r \le s k'$, the cross-reactive response alone suppresses viral growth for every $n$.

2. *Unequal replication rates.* When all $n$ strains persist with replication rates $r_1, \dots, r_n$, summing the quasi-steady-state growth condition across strains yields the escape criterion $\sum_{i=1}^n r_i > (p k + n\, s k') / u$, which reduces to $n > n_c$ when all $r_i = r$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the Nowak–May $n$-strain viral-immune ODE system with viral impairment of all immune responses ($-u v x_i$, $-u v z$).
2. Quasi-steady-state and asymptotic analysis of the equal-rate model, establishing clearance ($v \to 0$) below $n_c = p k / (u r - s k')$ and viral escape above $n_c$.
3. Extension to unequal strain replication rates $r_1, \dots, r_n$ and the persistence regime where $\sum_{i=1}^n r_i > (p k + n\, s k')/u$ separates control from escape.

## Sources

- M. A. Nowak and R. M. May, "Mathematical biology of HIV infections: antigenic variation and diversity threshold", *Mathematical Biosciences* 106 (1991), 1–21.
- M. A. Nowak, R. M. Anderson, A. R. McLean, T. F. W. Wolfs, J. Goudsmit, and R. M. May, "Antigenic diversity thresholds and the development of AIDS", *Science* 254 (1991), 963–969. <https://doi.org/10.1126/science.1683006>
