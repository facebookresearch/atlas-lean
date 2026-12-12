# Levin-Stewart-Chao resource-limited bacteria-phage chemostat equilibria

At the resource–bacteria–phage chemostat equilibrium, the bacterial density is fixed by phage parameters and independent of resource supply, while increased resource supply raises only the phage density.

Let resource $r$, bacteria $n$ and virulent phage $p$ satisfy $r' = D(r^0 - r) - e\psi(r)n$, $n' = n(\psi(r) - \delta p - D)$, $p' = p\bigl(\delta(\beta - 1)n - D\bigr)$, with $D, r^0, e, \delta > 0$, burst size $\beta > 1$ and increasing uptake $\psi$ with $\psi(0) = 0$ (no latent period; infected cells lyse immediately).

**Theorem (Levin, Stewart and Chao, 1977).** A positive equilibrium $(r^*, n^*, p^*)$ exists if and only if $\psi(r^*) > D$ where $r^*$ solves $D(r^0 - r^*) = e\psi(r^*)n^*$, and then

$$
n^* = \frac{D}{\delta(\beta - 1)}, \qquad p^* = \frac{\psi(r^*) - D}{\delta}.
$$

Thus $n^*$ does not depend on $r^0$, whereas $r^*$, and hence $p^*$, increase with $r^0$; with a latent period $T$ the bacterial equilibrium becomes $D/\bigl(\delta(\beta e^{-DT} - 1)\bigr)$. These formulas explain stable coexistence of bacteria and phage in resource-limited habitats and the role of resource supply in maintaining phage-resistant mutants.

## Depends on

None.

## Proof depends on

- [Global dynamics of the single-species chemostat](../../../Biology/population-dynamics/chemostat/global-dynamics-of-the-single-species-chemostat.md)
- [Routh–Hurwitz criterion for 2×2 matrices](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Resource–bacteria–phage chemostat model with adsorption, burst and latent period.
2. Equilibrium densities and their dependence on resource supply.
3. Existence and local stability conditions and implications for resistant mutants.

## Sources

- [B. R. Levin, F. M. Stewart and L. Chao, *Resource-limited growth, competition, and predation: a model and experimental studies with bacteria and bacteriophage*, Amer. Nat. 111 (1977), 3-24](https://doi.org/10.1086/283134)
