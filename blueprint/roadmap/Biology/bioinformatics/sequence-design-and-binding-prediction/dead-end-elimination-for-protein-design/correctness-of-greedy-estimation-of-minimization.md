# Correctness of greedy estimation of minimization

This page concerns Greedy Estimation of Minimization (GEM), the procedure that iMinDEE uses because the interval term its pruning needs depends on the unknown optimum. It asks what one round of pruning and A* search with a guessed interval tells us, and when that round must be repeated.

**Setting.** A design system has residue positions $i = 1, \dots, n$, each with a finite set of rotamers. A **continuous rotamer** $i_r$ is a voxel of side-chain dihedral angles around a modal conformation. A rotamer assignment $a$ picks one rotamer $i_{a_i}$ per position $i$, and its energy $E(a)$ is the pairwise-decomposable energy minimized over all dihedrals inside the chosen voxels. For each continuous rotamer and each pair, precompute lower bounds $E^-(i_r)$ and $E^-(i_r, j_s)$, the minimum of the internal and pairwise energy over the voxel(s) when no other side chain is present, and set

$$E^-(a) = E_{\mathrm{t}} + \sum_i E^-(i_{a_i}) + \sum_{i<j} E^-(i_{a_i}, j_{a_j}) \le E(a),$$

where $E_{\mathrm{t}}$ is the template energy. Let $a^\ast$ minimize $E^-$ and let $g$ be the minimized global minimum energy conformation (minGMEC), which minimizes $E$.

**Interval.** Define $I := E(g) - E^-(a^\ast) \ge 0$.

**Pruning with $I'$.** For a value $I' \ge 0$, pruning with $I'$ removes every rotamer $i_r$ for which some rotamer $i_t \ne i_r$ at the same position $i$ satisfies

$$E^-(i_r) + \sum_{j \ne i} \min_s E^-(i_r, j_s) - I' \;>\; E^-(i_t) + \sum_{j \ne i} \max_s E^-(i_t, j_s),$$

where $\min_s$ and $\max_s$ range over the rotamers $j_s$ at position $j$; when $I' \ge I$ this is the test of [iMinDEE pruning criterion](imindee-pruning-criterion.md).

**Greedy estimation of minimization.** Since $I$ depends on the unknown $g$, guess $I_0 \ge 0$, prune with $I' = I_0$, and let A* enumerate the surviving assignments in increasing order of $E^-$, minimizing each, with $b$ the best minimized assignment found.

**Proposition (GEM correctness).** Put $I_1 := E(b) - E^-(a^\ast)$. If $I_1 \le I_0$ then $I \le I_0$, so no pruning step removed $g$ and $b$ is the minGMEC; otherwise $I \le I_1$ and one more pruning and search with $I' = I_1$ is guaranteed to find the minGMEC.

## Expansion

The GEM check uses $E(b) \ge E(g)$, so $I_1 \ge I$ always.

## Sources

- P. Gainza, K. E. Roberts, B. R. Donald, "Protein design using continuous rotamers", PLoS Computational Biology 8 (2012) e1002335, Results, section "Greedy Estimation of Minimization (GEM)", Equation (8), Proposition 2, <https://doi.org/10.1371/journal.pcbi.1002335> (PMC3257257).
