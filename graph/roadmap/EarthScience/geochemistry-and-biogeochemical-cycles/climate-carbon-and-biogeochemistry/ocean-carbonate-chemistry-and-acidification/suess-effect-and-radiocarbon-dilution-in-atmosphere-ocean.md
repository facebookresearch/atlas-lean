# Suess effect: fossil-carbon delta-13C and radiocarbon dilution

Mixing radiocarbon-free fossil carbon with $\delta^{13}\mathrm{C}$ below background into a well-mixed reservoir strictly lowers its $\delta^{13}\mathrm{C}$ as the fossil share grows; normalized $\Delta^{14}\mathrm{C}$ also falls strictly, provided the $\delta^{13}\mathrm{C}$ gap $\delta_0-\delta_f$ is at most $1+\delta_f$: the Suess effect.

Let a well-mixed reservoir hold $N_0>0$ mol of $^{12}\mathrm{C}$ with isotope ratios ${}^{13}r_0={}^{13}\mathrm{C}/{}^{12}\mathrm{C}>0$ and ${}^{14}r_0={}^{14}\mathrm{C}/{}^{12}\mathrm{C}>0$, and add $N_f\ge0$ mol of fossil $^{12}\mathrm{C}$ with ratios ${}^{13}r_f>0$ and ${}^{14}r_f=0$ (fossil carbon is far older than the radiocarbon mean life). Isotope deltas are taken relative to a standard ratio $r_{\mathrm{std}}>0$, $\delta=r/r_{\mathrm{std}}-1$, and are usually quoted in units of $10^{-3}$ (‰). Write $\delta_0$ and $\delta_f$ for the background and fossil $\delta^{13}\mathrm{C}$, so $\delta_f>-1$, and assume $d=\delta_0-\delta_f>0$. For samples compared on the same date against a fixed standard, with no age or decay correction (the general reporting conventions add these), normalized radiocarbon is

$$
\Delta^{14}\mathrm{C}=\frac{{}^{14}r}{r_{\mathrm{abs}}}\Bigl(\frac{1+\delta_{\mathrm{N}}}{1+\delta^{13}\mathrm{C}}\Bigr)^2-1,
$$

with fixed constants $r_{\mathrm{abs}}>0$, the absolute radiocarbon standard, and $\delta_{\mathrm{N}}=-25\times10^{-3}$, the normalization value; fossil carbon has $\Delta^{14}\mathrm{C}=-1$, that is $-1000$‰. Let $w=N_f/(N_0+N_f)\in[0,1)$ be the fossil share of $^{12}\mathrm{C}$.

**Theorem.** (1) After mixing, $\delta_{\mathrm{mix}}=(1-w)\delta_0+w\delta_f$ and ${}^{14}r_{\mathrm{mix}}=(1-w)\,{}^{14}r_0$ exactly, so $\delta_{\mathrm{mix}}$ is strictly decreasing in $w$. (2) The derivative of $\ln(1+\Delta^{14}\mathrm{C}_{\mathrm{mix}})$ in $w$ has the sign of $d(1-w)-(1+\delta_f)$. Hence $\Delta^{14}\mathrm{C}_{\mathrm{mix}}$ is strictly decreasing on $[0,1)$ if and only if $d\le1+\delta_f$; if $d>1+\delta_f$, a small fossil addition raises it. In all cases $\Delta^{14}\mathrm{C}_{\mathrm{mix}}\to-1$ as $w\to1$. (3) Since $w$ is strictly increasing in $N_f$, the same holds in $N_f$. (4) With $u_0={}^{13}r_0+{}^{14}r_0$ and $u_f={}^{13}r_f$, the fossil share $f$ of total carbon satisfies

$$
f-w=\frac{w(1-w)(u_f-u_0)}{1+(1-w)u_0+wu_f},
$$

so $|\delta_{\mathrm{mix}}-((1-f)\delta_0+f\delta_f)|\le d\,|u_f-u_0|/4$.

Subsequent exchange with the ocean and land biosphere, which dilutes the signal, is outside this statement.

## Depends on

- [Atmosphere–ocean–land total carbon changes only by external fluxes](../../carbon-cycle-reservoirs/carbon-atmosphere-ocean-land.md)

## Proof depends on

None.

## Expansion

Each isotope is conserved, so ${}^{13}r_{\mathrm{mix}}=(N_0\,{}^{13}r_0+N_f\,{}^{13}r_f)/(N_0+N_f)$ is the $w$-weighted mean, and $\delta$ is affine in $r$; likewise ${}^{14}r_{\mathrm{mix}}=(1-w)\,{}^{14}r_0$. With $\delta_{\mathrm{mix}}=\delta_0-wd$,

$$
\frac{\partial}{\partial w}\ln\bigl(1+\Delta^{14}\mathrm{C}_{\mathrm{mix}}\bigr)=-\frac{1}{1-w}+\frac{2d}{1+\delta_{\mathrm{mix}}}=\frac{d(1-w)-(1+\delta_f)}{(1-w)(1+\delta_{\mathrm{mix}})},
$$

whose numerator is largest at $w=0$; at $d=1+\delta_f$ it vanishes only there. The limit holds because $1+\delta_{\mathrm{mix}}\ge1+\delta_f>0$ keeps the normalization factor bounded while ${}^{14}r_{\mathrm{mix}}\to0$. For item 4, $f=w(1+u_f)/\bigl((1-w)(1+u_0)+w(1+u_f)\bigr)$; subtract $w$, and use $w(1-w)\le1/4$ and a denominator at least 1.

## Sources

- H. E. Suess, Radiocarbon Concentration in Modern Wood, Science 122 (1955), 415–417, [DOI:10.1126/science.122.3166.415.b](https://doi.org/10.1126/science.122.3166.415.b)
- C. D. Keeling, The Suess effect: 13Carbon-14Carbon interrelations, Environ. Int. 2 (1979), 229–300, [DOI:10.1016/0160-4120(79)90005-9](https://doi.org/10.1016/0160-4120%2879%2990005-9)
- M. Stuiver and H. A. Polach, Discussion: Reporting of 14C Data, Radiocarbon 19 (1977), 355–363
