# Nowak–May HIV antigenic diversity threshold

This node covers the antigenic diversity threshold model of M. A. Nowak and R. M. May (1991; *Virus Dynamics*, Chapter 12) and Nowak et al. (1991), proposed to explain the collapse of immune control during chronic HIV infection. Consider $n$ antigenically distinct viral strains with densities $v_1, \dots, v_n$ sharing a common replication rate $r > 0$, each stimulating its own strain-specific immune response $x_i$, together with a cross-reactive response $z$, while the total viral load impairs *every* immune response:

$$
\dot{v}_i = v_i\,(r - p x_i - s z), \qquad \dot{x}_i = k v_i - u v\, x_i, \qquad \dot{z} = k' v - u v\, z,
$$

where $v = \sum_{i=1}^n v_i$ is the total viral load, $p, s$ are the killing rates and $k, k'$ the stimulation rates of the specific and cross-reactive responses, and $u$ is the rate of immune impairment.

In the equal-rate model, when $u r > s k'$, there is an antigenic diversity threshold

$$
n_c = \frac{p k}{u r - s k'}
$$

($p k / (u r)$ when $s = 0$): below $n_c$ the immune system regulates and clears the viral population ($v \to 0$), whereas once antigenic diversity $n$ exceeds $n_c$ immune control collapses and total viral load grows without bound (Nowak and May 1991; Nowak et al. 1991; Nowak and May 2000, Chapter 12). When $u r \le s k'$, the cross-reactive response alone suppresses viral growth for every $n$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the Nowak–May $n$-strain viral-immune ODE system with viral impairment of all immune responses ($-u v x_i$, $-u v z$).
2. Analysis of the equal-rate antigenic diversity threshold $n_c = p k / (u r - s k')$, showing clearance ($v \to 0$) for $n < n_c$ (and for all $n$ when $u r \le s k'$) versus immune collapse and viral escape for $n > n_c$.

## Sources

- M. A. Nowak and R. M. May, "Mathematical biology of HIV infections: antigenic variation and diversity threshold", *Mathematical Biosciences* 106 (1991), 1–21.
- M. A. Nowak, R. M. Anderson, A. R. McLean, T. F. W. Wolfs, J. Goudsmit, and R. M. May, "Antigenic diversity thresholds and the development of AIDS", *Science* 254 (1991), 963–969. <https://doi.org/10.1126/science.1683006>
- M. A. Nowak and R. M. May, *Virus Dynamics: Mathematical Principles of Immunology and Virology*, Oxford University Press, Oxford, 2000, Chapter 12 ("Simple antigenic variation").
