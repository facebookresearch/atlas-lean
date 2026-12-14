# Coupling inequalities and monotonicity of the coloured seed-bank coalescent

In the [coloured seed-bank coalescent](coloured-seed-bank-coalescent-coupling.md) with $c,K\in(0,\infty)$, forgetting the individual colours recovers the [ordinary seed-bank coalescent](marked-active-dormant-seed-bank-coalescent-on-n.md).

Let $\underline N_t$ and $\underline M_t$ count active and dormant blocks, respectively, that contain at least one white individual. For the ordinary counts $N_t,M_t$, the same construction gives, for every starting configuration of $n$ active and $m$ dormant blocks, with either count allowed to be countably infinite,

$$
\mathbb P\!\left(
\forall t\geq0:\quad
N_t^{(n,m)}\geq\underline N_t^{(n,m)}
\ \text{and}\
M_t^{(n,m)}\geq\underline M_t^{(n,m)}
\right)=1.
$$

Both $\underline N_t$ and $\underline N_t+\underline M_t$ are nonincreasing.

## Depends on

- [Coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)
- [The seed-bank coalescent on the natural numbers](marked-active-dormant-seed-bank-coalescent-on-n.md)

## Proof depends on

- [Kolmogorov extension theorem](../../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- Projection of coloured partitions and inclusion of blocks containing white labels.

## Expansion

Prove the simultaneous count inequalities by inclusion of white-containing blocks, and prove that $\underline N_t$ and $\underline N_t+\underline M_t$ are nonincreasing from coalescence, deactivation, and blue colouring at reactivation.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4.1, Definition 4.2, Remark 4.3, and Proposition 4.4.
