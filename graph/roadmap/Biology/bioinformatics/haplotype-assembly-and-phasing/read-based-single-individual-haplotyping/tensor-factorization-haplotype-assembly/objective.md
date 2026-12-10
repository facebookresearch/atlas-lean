# Masked factorization objective

**Masked factorization objective** (Hashemi, Zhu and Vikalo, *BMC Genomics* 19 (Suppl 4)
(2018) 191, Eqs. (7) and (8)). For real matrices $U \in \mathbb R^{n \times k}$ and
$\bar V \in \mathbb R^{4m \times k}$,

$$f(U, \bar V) = \tfrac12 \big\|P_\Omega\big(\bar R - U \bar V^\top\big)\big\|_F^2,$$

half the sum of the squares of the entries of $P_\Omega(\bar R - U \bar V^\top)$.
