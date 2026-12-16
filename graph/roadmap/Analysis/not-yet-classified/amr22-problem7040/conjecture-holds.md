# Conjecture holds

Resolved true: Problem 7.40 of Hayman-Lingham (arXiv:1809.07200v2) asks exactly the Lean
question: closed discs D(z_j,r) disjoint and contained in |z|<=1/2, h harmonic in Omega with h=1
on |z|=1 and h=0 on the discs, and asks for delta>0 with r<=delta and N>=[1/r]^(2-delta)
implying the integral of h(z_j+2re^{i theta}) over [0,2pi] is <= r^(2+delta) for at least one j.
Update 7.40 of the same book states it has been proved by Lewis and Wu. Lean matches clause by
clause (floor, endpoints r<=delta, existential j; mean-value HarmonicOn plus continuity on the
closed disc pins h uniquely by the maximum principle). Polarity holds. The Lewis-Wu paper itself
is paywalled and was not opened; the book update is the explicit maintained record, as accepted
for other moved AMR22 entries. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: W. K. Hayman and E. F. Lingham, Research
Problems in Function Theory, Problem 7.40 and Update 7.40, https://arxiv.org/abs/1809.07200v2;
J. L. Lewis and J.-M. G. Wu, On conjectures of Arakelyan and Littlewood, J. Analyse Math. 50
(1988), 259-283, https://doi.org/10.1007/BF02796126. Moved from
`OpenConjectures/Analysis/AMR22Problem7040`.
