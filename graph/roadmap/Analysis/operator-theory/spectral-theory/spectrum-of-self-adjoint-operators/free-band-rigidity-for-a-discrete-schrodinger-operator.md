# Free-band rigidity for a whole-line discrete Schrödinger operator

Let $(b_n)_{n\in\mathbb Z}$ be a bounded sequence of real numbers, and let $W$ be the operator on $\ell^2(\mathbb Z)$ defined by

$$(Wu)_n=u_{n-1}+b_nu_n+u_{n+1}.$$

Let $W_0$ be the free operator, the case $b_n=0$ for every $n$. If the **entire spectrum** of $W$ lies in $[-2,2]$, that is, $\sigma(W)\subset[-2,2]$, then $W=W_0$: $b_n=0$ for every $n$.

## Depends on

- [The sequence space $\ell^2(\mathbb Z)$](../almost-mathieu-operator/ell-two.md)

## Proof depends on

- [Positivity iff spectrum nonnegative](positive-iff-spectrum-nonneg.md)
- [Cauchy–Schwarz for a positive semidefinite Hermitian form](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

These two inputs occur in the elementary argument adapted from Paulin. Killip and Simon’s published proof instead uses their whole-line sum rules in §10.

## Sources

- R. Killip and B. Simon, *Sum rules for Jacobi matrices and their applications to spectral theory*, Ann. of Math. 158 (2003), 253–321, [§10, Theorem 10.1, p. 313; proof p. 317](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n1-p05.pdf#page=61) ([arXiv:math-ph/0112008v2](https://arxiv.org/abs/math-ph/0112008v2)).
- Frédéric Paulin, *Compléments de théorie spectrale et d’analyse harmonique*, 2018–2019, [Exercise E.53(4), pp. 149–150](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=149), [solution, pp. 194–195](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=194). The exercise assumes equality with the band for the shifted operator; the containment statement above is Killip and Simon’s.
