# Berestycki-Etheridge-Véber large-scale behaviour of the spatial Lambda-Fleming-Viot process

Started from two types on complementary half-spaces, the spatial $\Lambda$-Fleming-Viot process at large scales converges to a deterministic limit when lineages are Brownian in $d \ge 2$, and otherwise to the indicator of a random set.

Let $d \ge 1$ and consider the spatial $\Lambda$-Fleming-Viot process on $\mathbb R^d$ with two types $0$ and $1$, started with type $1$ on $\{x_1 \le 0\}$ and type $0$ on $\{x_1 \gt 0\}$. Its events are either purely local or include large-scale extinction-recolonisation events, with frequencies chosen so that, under the rescaling of space by $n$ and time by $n^{\alpha}$, the ancestral lineage of a single individual converges to a symmetric $\alpha$-stable process with $\alpha \in (1,2]$, $\alpha = 2$ meaning Brownian motion. Let $w^n_t(x)$ be the rescaled frequency of type $1$.

**Theorem (Berestycki, Etheridge and Véber, 2013).** If $\alpha = 2$ and $d \ge 2$, then $w^n_t(x)$ converges to the deterministic solution of the heat equation started from $\mathbf 1_{\{x_1 \le 0\}}$. In all other cases ($d = 1$, or $\alpha \lt 2$) $w^n$ converges to a random limit of the form

$$
w_t(x) = \mathbf 1_{\{x \in A_t\}},
$$

for a random set $A_t$, so there is no local coexistence of types in the limit; the set $A_t$ is characterised through a dual system of coalescing symmetric $\alpha$-stable processes.

## Depends on

- [Spatial Λ-Fleming–Viot lineages exist when ∫ u r^d ζ is finite](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-under-int-u-r-d-zeta-infinity.md)
- [Pairwise coalescence time in the spatial Λ-Fleming–Viot process as a Cox process](../../../coalescent-theory/structured-coalescent/pairwise-coalescence-time-in-the-slfv-as-a-cox-process.md)

## Proof depends on

- [Lineages of the spatial Λ-Fleming–Viot model with bounded event radius](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-bounded-radius-and-finite-eve.md)
- [$\alpha$-stable Lévy processes and self-similarity](../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/alpha-stable-levy-processes-and-scaling.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The spatial $\Lambda$-Fleming-Viot process with local and large-scale events and the scaling under which lineages converge to stable processes.
2. Duality with coalescing lineages and the limiting system of coalescing symmetric stable processes.
3. Deterministic heat-equation limit for Brownian lineages in $d \ge 2$ and random-set limit otherwise.

## Sources

- [Berestycki, Etheridge and Véber, *Large scale behaviour of the spatial Lambda-Fleming–Viot process*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques (2013)](https://doi.org/10.1214/11-aihp471)
