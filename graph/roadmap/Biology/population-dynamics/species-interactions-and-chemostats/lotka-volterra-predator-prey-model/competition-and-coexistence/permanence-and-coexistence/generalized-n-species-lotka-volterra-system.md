# Generalized n-species Lotka–Volterra system and permanence

The generalized $n$-species Lotka–Volterra (GLV) system evolves population densities on the nonnegative orthant $\mathbb{R}_{\ge 0}^n$ via $\dot{x}_i = x_i(r_i + (Ax)_i)$; the community is permanent (uniformly persistent and dissipative) when a compact interior set eventually traps all positive trajectories uniformly away from extinction and infinity.

**Definition.** Fix $n \ge 1$, an intrinsic growth-rate vector $r \in \mathbb{R}^n$, and an interaction matrix $A = (a_{ij}) \in \mathbb{R}^{n \times n}$.

1. **Generalized Lotka–Volterra ODE:** On the nonnegative orthant $\mathbb{R}_{\ge 0}^n$,

$$\dot{x}_i = x_i \left(r_i + \sum_{j=1}^n a_{ij}\, x_j\right) \qquad (i = 1, \dots, n).$$

Every coordinate face $\{x \in \mathbb{R}_{\ge 0}^n : x_i = 0\ (i \in I)\}$ and the open positive orthant $\mathbb{R}_{>0}^n$ are invariant under the local flow.

2. **Permanence (uniform persistence with dissipativity):** The GLV system is **permanent** if every solution starting in $\mathbb{R}_{>0}^n$ exists for all $t \ge 0$ and there exist uniform constants $0 < \delta \le M < \infty$ such that for every $x(0) \in \mathbb{R}_{>0}^n$ there is $T = T(x(0)) \ge 0$ with

$$\delta \le x_i(t) \le M \qquad (\forall i \in \{1, \dots, n\},\ \forall t \ge T).$$

Permanence allows oscillatory or chaotic coexistence while ruling out asymptotic extinction of any species from positive initial abundances.

## Depends on

- [Generalized Lotka–Volterra vector field](../../../../replicator-dynamics-and-evolutionary-stability/replicator-and-lotka-volterra-equivalence/lv-field.md)

## Proof depends on

None.

## Sources

- J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University Press (1998), Ch. 5 (§5.1) and Ch. 13 (§13.1). <https://doi.org/10.1017/cbo9781139173179>
