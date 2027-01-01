# Nonnegative harmonic functions on the upper half-plane integrable along the imaginary axis vanish

Let $\mathbb{C}_{+}=\{z\in\mathbb{C}:\Im z>0\}$ be the upper half-plane. Suppose
$f:\mathbb{C}_{+}\to\mathbb{R}$ is harmonic and non-negative, and that for some $T\in\mathbb{R}$

$$
\int_{T}^{\infty}\lvert f(iy)\rvert\,dy\lt \infty.
$$

Then $f(z)=0$ for every $z\in\mathbb{C}_{+}$.

Only a tail of the imaginary axis matters. The source statement, which assumes $\int_{0}^{\infty}\lvert f(iy)\rvert\,dy\lt \infty$, is the special case $T = 0$. Integrability near $0$ is a genuine extra condition: $f(z) = \Im(-1/z)$ is nonnegative and harmonic, and equals $1/y$ at $iy$.

## Sources

- MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Functions of a complex variable; General properties of functions of one complex variable), problem `ma_proofbench_l2_20` (the case $T = 0$).
