# Coloured seed-bank coalescent coupling

Let $c,K\in(0,\infty)$. The coloured seed-bank coalescent augments the
[seed-bank coalescent on $\mathbb N$](marked-active-dormant-seed-bank-coalescent-on-n.md)
by assigning an active/dormant mark to each block and a white/blue colour to each individual label.
All labels are initially white. For a finite sample, its transitions are:

- Each pair of active blocks merges at rate $1$, preserving every individual's colour.
- Each active block becomes dormant at rate $c$, preserving every individual's colour.
- Each dormant block becomes active at rate $cK$, colouring all its individuals blue.

The process on $\mathbb N$ is the Markov process whose law is the projective limit of these finite-sample laws.
Let $\underline N_t$ and $\underline M_t$ count active and dormant blocks, respectively, that contain
at least one white individual.

## Depends on

- [The seed-bank coalescent on the natural numbers](marked-active-dormant-seed-bank-coalescent-on-n.md)

## Proof depends on

None.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4.1, Definition 4.2 and Remark 4.3.
