# Coloured seed-bank coalescent coupling

Let $c,K\in(0,\infty)$. The coloured seed-bank coalescent augments the
[seed-bank coalescent on $\mathbb N$](marked-active-dormant-seed-bank-coalescent-on-n.md)
by assigning an active/dormant mark to each block and a white/blue colour to each individual label.
All labels are initially white. For a finite sample, its transitions are:

- Each pair of active blocks merges at rate $1$, preserving every individual's colour.
- Each active block becomes dormant at rate $c$, preserving every individual's colour.
- Each dormant block becomes active at rate $cK$, colouring all its individuals blue.

The process on $\mathbb N$ is the unique Markov process obtained from the consistent finite-sample
laws by projective extension. Forgetting the individual colours recovers the ordinary seed-bank
coalescent.

Let $\underline N_t$ and $\underline M_t$ count active and dormant blocks, respectively, that contain
at least one white individual. For the ordinary counts $N_t,M_t$, the same construction gives, for
every starting configuration of $n$ active and $m$ dormant blocks, with either count allowed to be
countably infinite,

$$
\mathbb P\!\left(
\forall t\geq0:\quad
N_t^{(n,m)}\geq\underline N_t^{(n,m)}
\ \text{and}\
M_t^{(n,m)}\geq\underline M_t^{(n,m)}
\right)=1.
$$

A white block is discarded from the comparison when it reactivates. Both $\underline N_t$ and
$\underline N_t+\underline M_t$ are nonincreasing.

## Depends on

- [The seed-bank coalescent on the natural numbers](marked-active-dormant-seed-bank-coalescent-on-n.md)

## Proof depends on

- Consistency of finite marked-partition laws.
- [Kolmogorov extension theorem](../../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- Projection of coloured partitions and inclusion of blocks containing white labels.

## Expansion

1. Establish consistency under restriction to finite samples, using the individual reactivation
   histories to determine colours.
2. Construct the projective extension and identify its colour-forgetting projection with the
   ordinary seed-bank coalescent.
3. Prove the simultaneous count inequalities by inclusion of white-containing blocks, and establish
   the two monotonicities from coalescence, deactivation, and removal at reactivation.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4.1, Definition 4.2, the following remark, and the coupling proposition.
