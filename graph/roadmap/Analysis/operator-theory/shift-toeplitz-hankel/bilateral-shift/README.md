# Bilateral shift

On the standard basis of $\ell^2(\mathbb Z)$, the unweighted forward shift sends $e_j$ to $e_{j+1}$ and the backward shift reverses that translation. The entries below treat the two operators, truncated waves and their unit-circle spectrum before turning to weighted shifts. The weighted case distinguishes eigenvalues from other points of the spectrum and includes Paulin’s compact example.

## Translation and its coordinates

- [Bilateral shift of a sequence](bilateral-shift-fun.md)
- [Bilateral backward shift of a sequence](bilateral-backward-fun.md)
- [Bilateral shift as a linear map](bilateral-shift-lin-map.md)
- [Bilateral backward shift as a linear map](bilateral-backward-lin-map.md)
- [Bilateral shift operator](bilateral-shift-clm.md)
- [Bilateral backward shift operator](bilateral-backward-clm.md)

## Truncated waves and the unit circle

- [A unit scalar times its conjugate is one](mul-star-eq-one-of-norm-eq-one.md)
- [Conjugates of unimodular scalars are nonzero](star-ne-zero-of-norm-eq-one.md)
- [Multiplying a power of the conjugate by a unit scalar](mul-star-zpow.md)
- [Truncated approximate eigenfunction of the bilateral shift](approx-eigen-fun.md)
- [Truncated approximate eigenvector of the bilateral shift](approx-eigen-vec.md)
- [Norm of the truncated approximate eigenvector](norm-sq-approx-eigen-vec.md)
- [Applying $\mu I - T$ on $\ell^2(\mathbb{Z})$](algebra-map-sub-apply.md)
- [Coordinates of the residual of the truncated approximate eigenvector](residual-apply.md)
- [Residual of the truncated approximate eigenvector](norm-sq-residual-approx-eigen-vec.md)
- [Every point of the unit circle lies in the spectrum of the bilateral shift](mem-spectrum-bilateral-shift-clm-of-norm.md)
- [Spectrum of the bilateral shift](spectrum-bilateral-shift-clm.md)
- [Spectrum of the bilateral backward shift](spectrum-bilateral-backward-clm.md)

## Weighted translation

For bounded complex weights $(w_j)_{j\in\mathbb Z}$ the forward shift on
$\ell^2(\mathbb Z;\mathbb C)$ sends $e_j$ to $w_j e_{j+1}$. We write it as
$T=SD_w$: first multiply each coordinate by its weight, then translate one
place to the right.

- [Power norms of a bilateral weighted shift](power-norms-of-a-bilateral-weighted-shift.md)
- [Compactness of a bilateral weighted shift](compactness-of-a-bilateral-weighted-shift.md)
- [Eigenvector coordinates of a bilateral weighted shift](eigenvector-coordinates-of-a-bilateral-weighted-shift.md)
- [Point spectrum of a bilateral weighted shift with two tail limits](point-spectrum-with-two-tail-limits.md)
- [Spectrum of an invertible bilateral weighted shift with two tail limits](spectrum-with-two-tail-limits.md)
- [Paulin’s compact shift with alternating weights](paulin-compact-alternating-shift.md)

For the unweighted circle and the two-limit comparison, see Emma D’Aniello and Martina Maiuriello, [*On the spectrum of weighted shifts*](https://arxiv.org/pdf/2210.01510v1), arXiv:2210.01510v1 (2022), Proposition 2.2.8, p. 7, and Propositions 3.2.1–3.2.2, pp. 14–20. The [University of Campania publication record](https://iris.unicampania.it/handle/11591/483529) lists the paper in *RACSAM* **117** (2023). The compact example is from Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–2019, E.35, pp. 140, 167–168.
