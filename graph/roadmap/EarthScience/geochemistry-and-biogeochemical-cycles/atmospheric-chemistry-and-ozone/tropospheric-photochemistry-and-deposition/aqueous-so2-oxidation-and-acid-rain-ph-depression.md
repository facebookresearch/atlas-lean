# pH dependence of aqueous S(IV) oxidation by ozone and hydrogen peroxide

At fixed gas-phase and oxidant inputs, oxidation of dissolved sulfur(IV) by ozone in cloud water speeds up strictly with pH, so acidification suppresses it, whereas for the peroxide rate law with $K = 13\,\mathrm{L\,mol^{-1}}$ oxidation by hydrogen peroxide varies only by the factor $1.1299$ between pH 2 and 5.

**Setting.** Let cloud water at hydrogen-ion concentration $h > 0$ (in $\mathrm{mol\,L^{-1}}$) be in equilibrium with gaseous $\mathrm{SO_2}$ at partial pressure $p_S > 0$. By the effective Henry's-law relations, with Henry's constant $H_S > 0$ and acid constants $K_1, K_2 > 0$,

$$
[\mathrm{SO_2 \cdot H_2O}] = H_Sp_S, \qquad [\mathrm{HSO_3^-}] = \frac{H_SK_1p_S}{h}, \qquad [\mathrm{SO_3^{2-}}] = \frac{H_SK_1K_2p_S}{h^2}.
$$

Take the standard aqueous rate laws, with positive coefficients $k_0, k_1, k_2, k_P, K$ and dissolved oxidant concentrations $[\mathrm{O_3}]_{\mathrm{aq}} > 0$ and $[\mathrm{H_2O_2}]_{\mathrm{aq}} > 0$ held fixed:

$$
R_{\mathrm{O_3}} = \left(k_0[\mathrm{SO_2 \cdot H_2O}] + k_1[\mathrm{HSO_3^-}] + k_2[\mathrm{SO_3^{2-}}]\right)[\mathrm{O_3}]_{\mathrm{aq}}, \qquad R_{\mathrm{H_2O_2}} = \frac{k_P\,h\,[\mathrm{HSO_3^-}][\mathrm{H_2O_2}]_{\mathrm{aq}}}{1 + Kh}.
$$

**Theorem.**

(1) At fixed $p_S$ and $[\mathrm{O_3}]_{\mathrm{aq}}$, $R_{\mathrm{O_3}} = H_Sp_S[\mathrm{O_3}]_{\mathrm{aq}}\left(k_0 + k_1K_1/h + k_2K_1K_2/h^2\right)$ is strictly decreasing in $h$, hence strictly increasing in pH.

(2) At fixed $p_S$ and $[\mathrm{H_2O_2}]_{\mathrm{aq}}$, $R_{\mathrm{H_2O_2}} = k_PH_SK_1p_S[\mathrm{H_2O_2}]_{\mathrm{aq}}/(1 + Kh)$, a strictly decreasing function of $h$. Over $10^{-5} \le h \le 10^{-2}\,\mathrm{mol\,L^{-1}}$ (pH 2 to 5) its largest and smallest values differ by the factor $(1 + K \cdot 10^{-2}\,\mathrm{mol\,L^{-1}})/(1 + K \cdot 10^{-5}\,\mathrm{mol\,L^{-1}})$, which equals $1.129853\ldots$ for $K = 13\,\mathrm{L\,mol^{-1}}$ and is below $1.13$ whenever $K < 13.0147\,\mathrm{L\,mol^{-1}}$.

*Proof.* (1) Substitute the speciation; the two $h$-dependent terms are positive multiples of $1/h$ and $1/h^2$, and the $k_0$ term is constant. (2) The factor $h$ cancels against $1/h$ in $[\mathrm{HSO_3^-}]$, leaving a positive constant times $1/(1 + Kh)$. For $K = 13\,\mathrm{L\,mol^{-1}}$ the ratio is $1.13/1.00013 = 1.129853\ldots$, and the ratio $(1 + 10^{-2}K)/(1 + 10^{-5}K)$ is strictly increasing in $K$ and equals $1.13$ at $K = 0.13/(10^{-2} - 1.13\times10^{-5}) = 13.0147\ldots\,\mathrm{L\,mol^{-1}}$.

Seinfeld and Pandis give $K \approx 13\,\mathrm{L\,mol^{-1}}$ at $298\,\mathrm{K}$ for the peroxide pathway and values of $k_1$ and $k_2$ that differ by orders of magnitude, so in the limit where the constant $k_0$ channel is negligible, $R_{\mathrm{O_3}}$ falls by a factor between $10$ and $100$ per unit drop in pH. Exactly, if $c$, $b$ and $s$ denote the constant, bisulfite and sulfite contributions at the higher pH, the ratio of rates one pH unit apart is $(c + b + s)/(c + b/10 + s/100)$, which never exceeds $100$ and is at least $10$ exactly when $s \ge 10c$. The theorem compares the two rate laws at given inputs; which pathway dominates in a real cloud, and how fast sulfate formation acidifies it, depend also on the available ozone and hydrogen peroxide and on a proton budget that this page does not model. The effect of the resulting strong acid on rainwater pH is the strong-acid part of the $\mathrm{CO_2}$-buffered rainwater pH page.

## Depends on

- [Effective Henry's-law constant for dissociating atmospheric trace gases](effective-henrys-law-constant-for-dissociating-gases.md)

## Proof depends on

- [Effective Henry's-law constant for dissociating atmospheric trace gases](effective-henrys-law-constant-for-dissociating-gases.md)

## Sources

- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Sections 7.5.1–7.5.2
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 13.2 and Problem 13.3; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
