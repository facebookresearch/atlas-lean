# Fixed separation factors guarantee success after Graeffe iteration

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, with $m\in\mathbb C$ and $r>0$. Put $\rho_1=2\sqrt{2}/3$ and $\rho_2=4/3$. Assume that $\Delta$ is $(\rho_1,\rho_2)$-isolating for a group of $k$ roots: the root multisets in the inner and outer open disks coincide and have cardinality $k$, with multiplicities included. Then $T_k^G(\Delta,3/2,F)$ succeeds. The two radius factors are independent of $n$; the number of Graeffe iterations in the test is not.

## Depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)
- [Pellet’s test after shifting and squaring the roots](graeffe-test.md)

## Proof depends on

- [The roots and leading coefficient after Graeffe iteration](roots-after-squaring.md)
- [A separated root cluster passes the unaccelerated test](unaccelerated-separation.md)
- [Moving the coefficient test to the unit disk](unit-disk-test.md)

## Expansion

The shifted polynomial after squaring can have an unnormalized leading coefficient. Before applying the normalized criterion, multiply the iterate by a power of two that puts the absolute value of that coefficient in $(1/4,1]$. Both sides of the strict coefficient inequality acquire the same positive factor, and the roots and their multiplicities are unchanged. This uses the normalization remark after equation (1) in v4, p. 4.

After translating and scaling the disk, the two isolation radii are raised to the power given by repeated squaring. The needed numerical estimates place them within the range of the unaccelerated separation criterion.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), §3.2, Lemma 1(a) and (6)–(7), pp. 14–15; the rescaling convention follows equation (1), p. 4.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)
