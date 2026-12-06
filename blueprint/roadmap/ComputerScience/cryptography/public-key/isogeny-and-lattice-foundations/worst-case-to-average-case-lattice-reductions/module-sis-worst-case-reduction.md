# Worst-case to average-case reduction for Module-SIS

Average-case Module-SIS over a power-of-two cyclotomic ring is at least as hard as worst-case $\mathrm{Mod\text{-}GIVP}^{\eta_\varepsilon}_\gamma$ (and hence $\mathrm{Module\text{-}SIVP}$) on rank-$d$ module lattices over the same ring.

Let $K = \mathbb{Q}[X]/(X^n + 1)$ be a power-of-two cyclotomic number field of degree $n$ with ring of integers $R = \mathcal{O}_K = \mathbb{Z}[X]/(X^n + 1)$ embedded canonically into $\mathbb{C}^n$. Set $N = n d$ for rank $d \ge 1$, let $\varepsilon(N) = N^{-\omega(1)}$, let $m = \mathrm{poly}(N)$, $\beta = \mathrm{poly}(N) > 0$, and let $q \ge 2$ be an integer modulus with $\log q \le \mathrm{poly}(N)$ satisfying

$$
q \ge \beta \sqrt{N} \cdot \omega(\log N).
$$

Here $\mathrm{Module\text{-}SIS}_{d, m, q, \beta}$ is Langlois–Stehlé's M-SIS (Definition 3.5): given a uniform $A \in R_q^{d \times m}$, find $z \in R^m$ with $A z = 0 \bmod q$ and $0 < \|z\| \le \beta$, where $\|z\|$ is the Euclidean norm of the canonical embedding of $z$.

If there exists a probabilistic polynomial-time algorithm solving average-case $\mathrm{Module\text{-}SIS}_{d, m, q, \beta}$ over $R_q = R / q R$ with non-negligible probability, then there exists a probabilistic polynomial-time algorithm solving worst-case $\mathrm{Mod\text{-}GIVP}^{\eta_\varepsilon}_\gamma$ on every rank-$d$ module lattice $M \subset K^d$ for $\gamma \ge \beta \sqrt{N} \cdot \omega(\sqrt{\log N})$.

## Proof sketch

Follow Langlois–Stehlé (Theorem 3.6) by lifting the Micciancio–Regev Gaussian combining step and iterative basis-shortening reduction from arbitrary integer lattices to rank-$d$ $R$-modules, controlling the ring expansion factor in the canonical embedding so that the module-valued SIS combination yields $d$ $K$-linearly independent (and hence $N = nd$ $\mathbb{R}$-linearly independent) vectors of length at most $\gamma \cdot \eta_\varepsilon(M)$.

## Expansion

Derived here, not stated by Langlois–Stehlé: through the smoothing-parameter bound $\eta_\varepsilon(M) \le \lambda_N(M) \cdot \omega(\sqrt{\log N})$, the reduction also solves $\mathrm{Module\text{-}SIVP}_{\gamma'}$ for $\gamma' = \beta \sqrt{N} \cdot \omega(\log N)$.

Decompose into: (1) definition of rank-$d$ module lattices over $R = \mathbb{Z}[X]/(X^n + 1)$ and $\mathrm{Mod\text{-}GIVP}^{\eta_\varepsilon}_\gamma$ in the canonical embedding; (2) the module smoothing-parameter bound and regularity lemma for $R_q^d$; (3) the module combining step producing $R_q$-uniform Module-SIS challenges from discrete Gaussian samples on $q^{-1} M$; and (4) iterative shortening of a $K$-independent set of module vectors.

## Depends on

- [Module-SIS and Ring-SIS](../../lattice-and-code-based-cryptography/lattice-problems/module-sis.md)
- [Approximate lattice problems GapSVP and SIVP](gapsvp-and-sivp.md)
- [Ajtai–Micciancio–Regev worst-case to average-case reduction for SIS](ajtai-micciancio-regev-sis-reduction.md)

## Proof depends on

- [Module-SIS and Ring-SIS](../../lattice-and-code-based-cryptography/lattice-problems/module-sis.md)
- [Approximate lattice problems GapSVP and SIVP](gapsvp-and-sivp.md)
- [Smoothing parameter bound from the n-th successive minimum](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter-successive-minimum-bound.md)
- [Ajtai–Micciancio–Regev worst-case to average-case reduction for SIS](ajtai-micciancio-regev-sis-reduction.md)

## Sources

- A. Langlois and D. Stehlé, "Worst-case to average-case reductions for module lattices", *Designs, Codes and Cryptography* 75(3), 2015, Section 3, Theorem 3.6 ([DOI 10.1007/s10623-014-9938-4](https://doi.org/10.1007/s10623-014-9938-4)).
