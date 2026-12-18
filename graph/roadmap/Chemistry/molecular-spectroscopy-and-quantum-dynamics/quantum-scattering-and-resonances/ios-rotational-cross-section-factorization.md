# Infinite-Order Sudden Factorization Theorem

In the infinite-order sudden approximation for atom-linear-rotor collisions, every degeneracy-averaged rotational cross section is a 3j-weighted combination of the cross sections out of the ground level: $\sigma(j\to j')=(2j'+1)\sum_L\begin{pmatrix}j&L&j'\\0&0&0\end{pmatrix}^2\sigma(0\to L)$.

Use the atom-rotor setting of the close-coupling page, with interaction $V(R,\cos\gamma)$, collision wavenumber $k>0$ and reduced mass $\mu$. The infinite-order sudden (IOS) approximation replaces the rotor energies by zero and the centrifugal operator by $\bar{l}(\bar{l}+1)/R^2$ for a single orbital parameter $\bar{l}\ge0$. For each fixed orientation angle $\gamma\in[0,\pi]$ and each $\bar{l}$, let $\delta_{\bar{l}}(\gamma)$ be the phase shift of the single-channel radial equation

$$
\left(\frac{d^2}{dR^2}-\frac{\bar{l}(\bar{l}+1)}{R^2}+k^2-\frac{2\mu}{\hbar^2}V(R,\cos\gamma)\right)u=0,
$$

assumed measurable in $\gamma$, put $t_{\bar{l}}(\gamma)=1-e^{2i\delta_{\bar{l}}(\gamma)}$, and let $t_{\bar{l},L}$ be its Legendre coefficients, $t_{\bar{l}}(\gamma)=\sum_{L\ge0}t_{\bar{l},L}P_L(\cos\gamma)$ in $L^2([-1,1])$. The IOS degeneracy-averaged cross section from level $j$ to level $j'$ is

$$
\sigma(j\to j')=\frac{\pi}{k^2}\sum_{\bar{l}\ge0}(2\bar{l}+1)\,(2j'+1)\sum_{L\ge0}\begin{pmatrix}j&L&j'\\0&0&0\end{pmatrix}^2\frac{|t_{\bar{l},L}|^2}{2L+1},
$$

where the $\bar{l}$ series is assumed convergent. Then:

1. For every $L\ge0$, $\sigma(0\to L)=\frac{\pi}{k^2}\sum_{\bar{l}}(2\bar{l}+1)\frac{|t_{\bar{l},L}|^2}{2L+1}$.

2. For all $j,j'\ge0$,

    $$
    \sigma(j\to j')=(2j'+1)\sum_{L=|j-j'|}^{j+j'}\begin{pmatrix}j&L&j'\\0&0&0\end{pmatrix}^2\sigma(0\to L),
    $$

    where only $L$ with $j+L+j'$ even contribute.

3. For every $j$, $\sum_{j'\ge0}\sigma(j\to j')=\frac{\pi}{k^2}\sum_{\bar{l}}(2\bar{l}+1)\cdot\frac12\int_0^\pi|t_{\bar{l}}(\gamma)|^2\sin\gamma\,d\gamma$, the orientation-averaged cross section, independent of $j$.

## Context

The IOS factorization reduces all rotational energy-transfer cross sections to a single row of basic ones, a scaling law used to fit and extrapolate rotational relaxation rates in gases and in astrophysical line-transfer models.

## Depends on

- [Arthurs-Dalgarno Close-Coupling Theorem](arthurs-dalgarno-close-coupling.md)

## Proof depends on

- [Arthurs-Dalgarno Close-Coupling Theorem](arthurs-dalgarno-close-coupling.md)

## Expansion

Within the IOS approximation the close-coupling S-matrix becomes the operator of multiplication by $e^{2i\delta_{\bar{l}}(\gamma)}$ on the rotor sphere, and the transition amplitudes between $Y_{jm}$ and $Y_{j'm'}$ are integrals of $t_{\bar{l}}$ against products of spherical harmonics. Expanding $P_L$ by the addition theorem turns these into Gaunt coefficients, and summing over $m,m'$ with 3j orthogonality yields the displayed formula for $\sigma(j\to j')$. Part 1 is the case $j=0$, using $\begin{pmatrix}0&L&j'\\0&0&0\end{pmatrix}^2=\delta_{Lj'}/(2j'+1)$, and Part 2 follows by substitution. Part 3 uses $\sum_{j'}(2j'+1)\begin{pmatrix}j&L&j'\\0&0&0\end{pmatrix}^2=1$ and $\frac12\int|t|^2=\sum_L|t_L|^2/(2L+1)$. Prerequisites are 3j-symbol orthogonality and Gaunt integrals, Legendre expansions in $L^2$, and the derivation of the IOS amplitude from the close-coupling equations.

## Sources

- R. Goldflam, S. Green, D. J. Kouri, Infinite order sudden approximation for rotational energy transfer in gaseous mixtures, J. Chem. Phys. 67, 4149-4161 (1977): [doi:10.1063/1.435393](https://doi.org/10.1063/1.435393)
