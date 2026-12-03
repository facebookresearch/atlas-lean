# More interconnected economies: two examples

As in [interconnections and tail comovements](interconnections-and-tail-comovements.md), an economy with Leontief inverse $\mathcal L' = (I - \mu A')^{-1}$ is more interconnected than one with $\mathcal L = (I - \mu A)^{-1}$, both with the same $\mu \in (0, 1)$ and the same Domar weights, if $\mathcal L' = B\mathcal L$ for a stochastic matrix $B$.

**Theorem.**

1. *(Spreading the diagonal.)* Let $A$ be an input-output matrix and $0 \le \rho \le \mu\min_ia_{ii}$, with $\rho < 1$. Define

    $$a'_{ij} = \frac{1}{1-\rho}\Bigl(a_{ij} + \frac{\rho(1-\mu)}{n\mu} - \frac{\rho}{\mu}\mathbf 1_{\{i=j\}}\Bigr).$$

    Then $A'$ is an input-output matrix, $\mathcal L' = B\mathcal L$ with $b_{ij} = \rho/n + (1-\rho)\mathbf 1_{\{i=j\}}$, and the two economies have the same Domar weights when $\beta$ is uniform, $\beta_i = 1/n$.

2. *(No linkages.)* If $A = I$, so that each sector uses only its own good, then $\mathcal L = (1-\mu)^{-1}I$ and $v_i = \beta_i/(1-\mu)$. Every economy with the same $\mu$ and the same Domar weights is at least as interconnected, with $B = (1-\mu)\mathcal L'$.

**Proof.**

1. *Entries.* Each entry is nonnegative: off-diagonal entries are sums of nonnegative terms, and on the diagonal $a_{ii} - \rho/\mu \ge 0$. Each row sums to

    $$\frac{1}{1-\rho}\bigl(1 + \rho(1-\mu)/\mu - \rho/\mu\bigr) = \frac{1}{1-\rho}(1 - \rho) = 1.$$

    *The Leontief inverses.* Write $J = \frac1n\mathbf 1\mathbf 1^{\top}$. Then

    $$(1-\rho)\mu A' = \mu A + \rho(1-\mu)J - \rho I,$$

    so $(1-\rho)(I - \mu A') = I - \mu A - \rho(1-\mu)J + \rho I - \rho I$, which simplifies to $(1-\rho)(I - \mu A') = (I - \mu A) - \rho(1-\mu)J$. With $B = \rho J + (1-\rho)I$, we must show $(I - \mu A') B (I - \mu A)^{-1} = I$, that is, $(I - \mu A')B = I - \mu A$. Since $A\mathbf 1 = \mathbf 1$, we have $(I - \mu A)\mathbf 1 = (1-\mu)\mathbf 1$, so $(I - \mu A)J = (1-\mu)J$. Then

    $$(1-\rho)(I - \mu A')B = \bigl((I - \mu A) - \rho(1-\mu)J\bigr)\bigl(\rho J + (1-\rho)I\bigr).$$

    Expanding with $J^2 = J$ gives

    $$\rho(1-\mu)J + (1-\rho)(I - \mu A) - \rho^2(1-\mu)J - \rho(1-\rho)(1-\mu)J = (1-\rho)(I - \mu A).$$

    Dividing by $1 - \rho$ gives the identity. $B$ is stochastic.

    *Domar weights.* $v'^{\top} = \beta^{\top}B\mathcal L$, and $\beta^{\top}B = \beta^{\top}$ when $\beta = \frac1n\mathbf 1$, because $\mathbf 1^{\top}J = \mathbf 1^{\top}$. So $v' = v$.

2. $I - \mu I = (1-\mu)I$, so $v^{\top} = \beta^{\top}/(1-\mu)$. For any $\mathcal L'$, $\mathcal L' = B\mathcal L$ holds with $B = (1-\mu)\mathcal L'$. This is nonnegative because $\mathcal L' = \sum_k\mu^kA'^k \ge 0$, and its rows sum to

    $$(1-\mu)\mathcal L'\mathbf 1 = (1-\mu)(1-\mu)^{-1}\mathbf 1 = \mathbf 1.$$

    ∎

The source states part 1 for any $\beta$ with identical Domar weights; this page states the Domar-weight claim for uniform $\beta$, the case the computation covers.

## Depends on

- [Interconnections and tail comovements](interconnections-and-tail-comovements.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section IV.A, Examples 7 and 8. Pages 75–76.
