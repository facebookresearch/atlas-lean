# Equilibrium pH of CO2-buffered rainwater and its depression by net strong acid

Pure water in equilibrium with $\mathrm{CO_2}$ at partial pressure $p > 0$ has exactly one positive charge-balance root $h^{*} > \sqrt{K_w}$; if $K_w \ll K_HK_{a1}p$ and $K_{a2} \ll \sqrt{K_HK_{a1}p}$ (as at $298\,\mathrm{K}$, $p \approx 4\times10^{-4}\,\mathrm{atm}$), $h^{*} \approx \sqrt{K_HK_{a1}p}$, pH about $5.6$; net strong-acid anions $a > 0$ lower pH.

**Setting.** Let water at fixed temperature be in equilibrium with gaseous $\mathrm{CO_2}$ at partial pressure $p > 0$ (atm), with Henry's-law constant $K_H > 0$, apparent dissociation constants $K_{a1}, K_{a2} > 0$ of the dissolved pool $\mathrm{CO_2^{*}} = \mathrm{CO_2(aq)} + \mathrm{H_2CO_3}$, and water ion product $K_w > 0$. Write $h = [\mathrm{H^+}] > 0$ in $\mathrm{mol\,L^{-1}}$ and take activity coefficients as one. By the effective Henry's-law relations, $[\mathrm{HCO_3^-}] = K_HK_{a1}p/h$, $[\mathrm{CO_3^{2-}}] = K_HK_{a1}K_{a2}p/h^2$ and $[\mathrm{OH^-}] = K_w/h$. Let $a \in \mathbb{R}$ be a prescribed net charge, in equivalents per liter, of ions that take no part in the equilibria above: fully dissociated strong-acid anions such as $2[\mathrm{SO_4^{2-}}] + [\mathrm{NO_3^-}]$ minus spectator cations such as base cations and, under this stipulation, ammonium (whose acid–base equilibrium is not modeled), so that a dissolved neutral salt such as sodium chloride adds nothing. Electroneutrality reads

$$
h = a + \frac{K_w}{h} + \frac{K_HK_{a1}p}{h} + \frac{2K_HK_{a1}K_{a2}p}{h^2}.
$$

**Theorem.**

(1) *Pure water* ($a = 0$). The charge balance has exactly one positive root $h^{*}$, and $h^{*} > \sqrt{K_w}$, so the water is acidic relative to neutral water. Moreover $h^{*}/\sqrt{K_HK_{a1}p} \to 1$ when $K_w/(K_HK_{a1}p) \to 0$ and $K_{a2}/\sqrt{K_HK_{a1}p} \to 0$.

(2) *Net strong acid.* For every real $a$ the charge balance has exactly one positive root $h(a)$, the map $a \mapsto h(a)$ is strictly increasing, and $h(a) > a$; in particular $\mathrm{pH}(a) < \mathrm{pH}(0)$ for every $a > 0$ and $\mathrm{pH}(a) > \mathrm{pH}(0)$ for every $a < 0$.

*Proof.* (1) Set $A = K_w + K_HK_{a1}p > 0$ and $B = 2K_HK_{a1}K_{a2}p > 0$; multiplying by $h^2 > 0$ turns the charge balance into $g(h) = h^3 - Ah - B = 0$. Since $g(0) = -B < 0$, $g$ decreases on $(0, \sqrt{A/3}]$ and increases on $[\sqrt{A/3}, \infty)$ with $g(h) \to \infty$, so $g$ has exactly one positive root. As $g(\sqrt{A}) = -B < 0$, the root exceeds $\sqrt{A} > \sqrt{K_w}$. For $s = \sqrt{A} + \delta$ with $\delta = B/(2A)$, $g(s) = s(2\sqrt{A}\delta + \delta^2) - B > 2A\delta - B = 0$, so $h^{*} < \sqrt{A} + B/(2A)$. Dividing these two bounds by $\sqrt{K_HK_{a1}p}$, and using $B/(2A) \le K_{a2}$ and $\sqrt{A}/\sqrt{K_HK_{a1}p} = \sqrt{1 + K_w/(K_HK_{a1}p)}$, gives the limit. (2) $F(h) = h - K_w/h - K_HK_{a1}p/h - 2K_HK_{a1}K_{a2}p/h^2$ has $F'(h) > 0$ on $(0, \infty)$, $F(h) \to -\infty$ as $h \to 0^{+}$ and $F(h) \to \infty$ as $h \to \infty$, so $F$ is a strictly increasing bijection onto $\mathbb{R}$ and $h(a) = F^{-1}(a)$ is strictly increasing; $h(a) > a$ because the subtracted terms are positive.

At $298\,\mathrm{K}$, with $K_H \approx 3.4 \times 10^{-2}\,\mathrm{mol\,L^{-1}\,atm^{-1}}$, $K_{a1} \approx 4.3 \times 10^{-7}\,\mathrm{mol\,L^{-1}}$, $K_{a2} \approx 4.7 \times 10^{-11}\,\mathrm{mol\,L^{-1}}$, $K_w = 10^{-14}\,\mathrm{mol^2\,L^{-2}}$ and $p \approx 4 \times 10^{-4}\,\mathrm{atm}$, the product $K_HK_{a1}p \approx 5.8 \times 10^{-12}$ dominates $K_w$, and $h^{*} \approx 2.4 \times 10^{-6}$, so pH is about $5.6$. At fixed $p$ and temperature, rain with pH well below this baseline indicates net acid input beyond dissolved $\mathrm{CO_2}$, in polluted regions mostly sulfuric and nitric acid, though a sufficient amount of a dissolved weak acid can also lower pH. The open system here fixes the gas partial pressure and lets total dissolved carbon vary with $h$; the closed carbonate system, in which total dissolved carbon is fixed, has its own unique positive root (the alkalinity equation).

## Depends on

- [Effective Henry's-law constant for dissociating atmospheric trace gases](effective-henrys-law-constant-for-dissociating-gases.md)

## Proof depends on

- [Effective Henry's-law constant for dissociating atmospheric trace gases](effective-henrys-law-constant-for-dissociating-gases.md)

## Sources

- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 7.3.2
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 13.1.1; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
- R. J. Charlson and H. Rodhe, Factors controlling the acidity of natural rainwater, Nature 295 (1982), 683–685, [DOI:10.1038/295683a0](https://doi.org/10.1038/295683a0)
