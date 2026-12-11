# Fixed separation factors guarantee success after Graeffe iteration

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, with $m\in\mathbb C$ and $r>0$. Put $\rho_1=2\sqrt{2}/3$ and $\rho_2=4/3$. Suppose the inner open disk $\rho_1\Delta$ contains the selected $k$ roots, counted with multiplicity, and that $\rho_2\Delta\setminus\rho_1\Delta$ contains no root of $F$. Then $T_k^G(\Delta,3/2,F)$ succeeds. The two radius factors are independent of $n$; the number of Graeffe iterations in the test is not.

## Depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)
- [Pellet’s test after shifting and squaring the roots](graeffe-test.md)

## Proof depends on

- [The roots and leading coefficient after Graeffe iteration](roots-after-squaring.md)
- [A separated root cluster passes the unaccelerated test](unaccelerated-separation.md)
- [Moving the coefficient test to the unit disk](unit-disk-test.md)

## Expansion

After translating and scaling the disk, the two isolation radii are raised to the power given by repeated squaring. The needed numerical estimates place them within the range of the unaccelerated separation criterion.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A simple near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v3), arXiv:1509.06231v3 (published version: J. Symbolic Comput. 86, 51–96); §3.2, equations (6)–(7) and Lemma 3(a), p. 13; proof on p. 14. The inner factor is the exact value in (7), not a rounded decimal. Equation (1), p. 4, gives the input normalization.
