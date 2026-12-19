# Helpman-Melitz-Yeaple exports versus FDI

With heterogeneous firms, fixed costs of local production and iceberg trade costs, productivity sorts firms: the least productive exit, the next serve only the home market, the next also export, and the most productive serve foreign markets through foreign affiliates.

**Setting.** Two symmetric countries have equal wages normalized to one. A firm with productivity index $\Theta>0$ (productivity raised to the power $\sigma-1$, with CES elasticity $\sigma>1$) earns operating profit $\Theta B$ from a market it serves locally, where $B>0$ is the common demand level taken as given by firms. Serving the foreign market by exports is subject to symmetric [iceberg trade costs](iceberg-trade-cost-matrix.md) $d_{12}=d_{21}=\tau>1$. Profits are

$$
\pi_D=\Theta B-f_D,\qquad \pi_X=\Theta\tau^{1-\sigma}B-f_X,\qquad \pi_I=\Theta B-f_I,
$$

for domestic sales, exports and a foreign affiliate (FDI), with fixed costs $f_D,f_X,f_I>0$ satisfying

$$
f_D<\tau^{\sigma-1}f_X<f_I.
$$

A firm exits unless $\pi_D\ge 0$; an active firm serves the foreign market by whichever of exporting, FDI or not serving gives the highest profit.

**Theorem (Helpman, Melitz & Yeaple 2004).** Define

$$
\Theta_D=\frac{f_D}{B},\qquad \Theta_X=\frac{\tau^{\sigma-1}f_X}{B},\qquad \Theta_I=\frac{f_I-f_X}{(1-\tau^{1-\sigma})B}.
$$

Then $\Theta_D<\Theta_X<\Theta_I$, and a firm exits if $\Theta<\Theta_D$, serves only the domestic market if $\Theta_D\le\Theta<\Theta_X$, exports if $\Theta_X\le\Theta<\Theta_I$, and serves the foreign market through FDI if $\Theta\ge\Theta_I$ (ties broken toward the listed option).

**Proof.** $\Theta_D<\Theta_X$ is $f_D<\tau^{\sigma-1}f_X$, and $\Theta_X<\Theta_I$ reduces to $\tau^{\sigma-1}f_X<f_I$. Exporting beats not serving iff $\Theta\ge\Theta_X$, and FDI beats exporting iff $\Theta\ge\Theta_I$. FDI beats not serving iff $\Theta\ge f_I/B$, and $\Theta_X<f_I/B\le\Theta_I$ because $\tau^{\sigma-1}f_X<f_I$; so below $\Theta_X$ neither foreign option is profitable.

## Depends on

- [Iceberg trade costs between locations](iceberg-trade-cost-matrix.md)

## Proof depends on

None.

## Sources

- [Helpman, Melitz & Yeaple (2004), Export versus FDI with heterogeneous firms, American Economic Review](https://doi.org/10.1257/000282804322970814)
