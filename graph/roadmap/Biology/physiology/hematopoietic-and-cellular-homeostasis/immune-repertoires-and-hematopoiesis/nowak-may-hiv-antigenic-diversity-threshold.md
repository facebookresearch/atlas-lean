# Nowak–May HIV antigenic diversity threshold theorem

This node covers the antigenic diversity threshold theorem of M. A. Nowak and R. M. May (1991) explaining the sudden collapse of CD4+ T-cell immune control during chronic HIV infection. Consider $n$ antigenically distinct viral strains with densities $v_1, \dots, v_n$, each stimulating its own strain-specific immune response $x_i$ while *every* strain asymmetrically kills all CD4+ T-cell clones (including cross-reactive response $z$ and all $x_j$):

$$
\dot{v}_i = v_i\,(r_i - p x_i - s z), \qquad \dot{x}_i = k v_i - u v\, x_i, \qquad \dot{z} = k' v - u v\, z,
$$

where $v = \sum_{i=1}^n v_i$ is total viral load. Nowak and May proved that when viral strains have replication rates $r_i$ and immune killing exceeds a threshold against total viral load, immune control ($\sum_i v_i$ bounded) holds if and only if the number $n$ of coexisting antigenic variants lies below a sharp *antigenic diversity threshold*

$$
\sum_{i=1}^n r_i < \frac{p k + s k'}{u} \qquad \left(\text{reducing to } n < n_c = \frac{p k}{u\, r} \text{ when } r_i = r,\; s = 0\right).
$$

Once mutation pushes viral diversity $n$ past $n_c$, the positive controlled equilibrium ceases to exist and total viral load escapes uncontrollably while immune populations collapse.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the Nowak–May $n$-strain viral-immune ODE system with asymmetric viral killing of CD4+ T cells ($-u v x_i$).
2. Exact equilibrium and invariance analysis computing the sum of strain-specific immune controls $\sum_i x_i$ and proving the sharp stability condition $\sum_{i=1}^n r_i < (p k + s k') / u$.
3. Proof of the diversity-threshold collapse: for $n > n_c$ total viral load $v(t) \to \infty$ (unbounded escape) regardless of initial conditions with $v_i(0) > 0$.

## Sources

- M. A. Nowak and R. M. May, "Mathematical biology of HIV infections: antigenic variation and diversity threshold", *Mathematical Biosciences* 106 (1991), 1–21.
- M. A. Nowak, R. M. Anderson, A. R. McLean, T. F. W. Wolfs, J. Goudsmit, and R. M. May, "Antigenic diversity thresholds and the development of AIDS", *Science* 254 (1991), 963–969.
