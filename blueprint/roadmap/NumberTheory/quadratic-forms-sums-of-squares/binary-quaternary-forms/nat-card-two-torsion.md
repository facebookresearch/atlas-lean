# The number of classes of order dividing $2$

Let $\Delta < 0$ with
$\Delta \equiv 0$ or $1 \pmod 4$, and let $\omega(\Delta)$ be the number of distinct primes dividing
$\Delta$. The elements $x$ with $x^2 = 1$ of the form class group of positive definite forms of
discriminant $\Delta$ number $2^{\omega(\Delta)}$ if $\Delta \equiv 0 \pmod{32}$,
$2^{\omega(\Delta) - 2}$ if $\Delta \equiv 4 \pmod{16}$, and $2^{\omega(\Delta) - 1}$ otherwise.

## Sources

- Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in* $\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, read in the preprint arXiv:2405.06456v2, proof of Proposition 7.6, p. 21: "the classical fact (see e.g. [10, Proposition 3.11] and the isomorphism in [10, (3.19)])" giving the $2$-rank $\rho_2(\mathrm{cl}(\Delta))$ in these three cases, [10] being D. A. Cox, *Primes of the form* $x^2 + ny^2$. The count is `BinaryQuadraticForm.ncard_ambiguous_reduced_forms` with $d = |\Delta|$.
