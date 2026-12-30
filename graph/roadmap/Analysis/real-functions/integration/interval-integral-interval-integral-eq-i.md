# Cauchy's formula for the twice-iterated integral

Let $E$ be a real normed space, let
$\alpha, \beta$ be real numbers and let $f : \mathbb{R} \to E$ be interval integrable on
$[\alpha, \beta]$. Then for every $s \in [\alpha, \beta]$,

$$\int_\alpha^s \Bigl(\int_\alpha^t f(\tau)\,d\tau\Bigr)\,dt = \int_\alpha^s (s - t)\, f(t)\,dt.$$

The source's setting, with $E$ a Banach space, $\alpha \le \beta$ and $f$ continuous on
$[\alpha, \beta]$, is a special case. Completeness of $E$ is not needed (without it every Bochner
integral is $0$), and $\alpha \le \beta$ is implied by the existence of $s \in [\alpha, \beta]$.

## Sources

- MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level I (Real functions; Functions of one variable), problem `ma_proofbench_l1_44`.
