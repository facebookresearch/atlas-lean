# In-cloud Henry's-law gas scavenging fraction

In a cloud with liquid-to-gas volume ratio $L_w = V_{\mathrm{liq}}/V_{\mathrm{gas}} > 0$, Henry's-law equilibrium places the fraction $f_{\mathrm{aq}} = H^{*}RTL_w/(1 + H^{*}RTL_w)$ of a soluble gas in the drops, which increases strictly from $0$ to $1$ as $H^{*}RTL_w$ grows and does not depend on the gas's partial pressure.

**Setting.** Consider a uniform cloudy air parcel at temperature $T > 0$ containing a gas volume $V_{\mathrm{gas}} > 0$ and a liquid-water volume $V_{\mathrm{liq}} > 0$, and write $L_w = V_{\mathrm{liq}}/V_{\mathrm{gas}}$ (typically $10^{-7}$ to $10^{-6}$). A trace gas $X$ with partial pressure $p_X > 0$ dissolves to the total aqueous concentration $[X]_{\mathrm{aq}} = H^{*}p_X$, where $H^{*} > 0$ is its effective Henry's-law constant at the prevailing, fixed pH (so $H^{*}$ already counts any fast aqueous dissociation). Assume gas–aqueous equilibrium, ideal dilute solution, ideal gas, and no other phase, and use consistent units: for $H^{*}$ in $\mathrm{mol\,L^{-1}\,atm^{-1}}$, take $R = 0.08206\,\mathrm{L\,atm\,mol^{-1}\,K^{-1}}$. The product $H_{cc} = H^{*}RT$ is the dimensionless (concentration over concentration) Henry constant.

**Theorem.** The moles of $X$ in the aqueous and gas phases are $H^{*}p_XV_{\mathrm{liq}}$ and $p_XV_{\mathrm{gas}}/(RT)$, so the aqueous fraction of the total is

$$
f_{\mathrm{aq}} = \frac{H^{*}RT\,L_w}{1 + H^{*}RT\,L_w} \in (0, 1),
$$

independent of $p_X$, strictly increasing in each of $H^{*}$ and $L_w$, with $f_{\mathrm{aq}} \to 0$ as $H^{*}RTL_w \to 0$ and $f_{\mathrm{aq}} \to 1$ as $H^{*}RTL_w \to \infty$; half of $X$ is dissolved exactly when $H^{*}RTL_w = 1$.

*Proof.* With $x = H^{*}RTL_w > 0$, the ratio of aqueous to gaseous moles is $H^{*}p_XV_{\mathrm{liq}} \cdot RT/(p_XV_{\mathrm{gas}}) = x$, so $f_{\mathrm{aq}} = x/(1 + x)$, whose derivative $1/(1 + x)^2$ is positive; the limits are immediate, and $p_X$ cancels.

**Volume conventions.** If instead $\phi = V_{\mathrm{liq}}/(V_{\mathrm{liq}} + V_{\mathrm{gas}}) \in (0, 1)$ denotes the liquid fraction of the total cloudy volume, then $L_w = \phi/(1 - \phi)$ and the exact fraction is $f_{\mathrm{aq}} = H^{*}RT\phi/(1 - \phi + H^{*}RT\phi)$; for real clouds $\phi \le 10^{-5}$ and the two conventions agree to that relative accuracy. For $L_w = 10^{-6}$ and $T = 280\,\mathrm{K}$, half dissolution needs $H^{*} \approx 4 \times 10^{4}\,\mathrm{mol\,L^{-1}\,atm^{-1}}$, so only highly soluble gases (such as $\mathrm{HNO_3}$, or $\mathrm{H_2O_2}$ at about $10^{5}$) are scavenged efficiently by cloud water.

**Related: below-cloud washout of particles.** Rain also removes aerosol particles by collision below cloud. With a raindrop size distribution $N(D) \ge 0$, terminal fall speeds $v(D) > 0$ and collection efficiencies $E(D) \in [0, 1]$ for particles of a given size, and neglecting the particles' own settling relative to the drops in a well-mixed layer, the scavenging coefficient is $\Lambda = \int_0^\infty \frac{\pi}{4}D^2v(D)E(D)N(D)\,dD$ and $dC/dt = -\Lambda C$, so $C(t) = C(0)\exp(-\int_0^t \Lambda(s)\,ds)$ for a locally integrable $\Lambda$ when the drop spectrum changes in time. Equal rainfall intensity fixes $\int D^3v(D)N(D)\,dD$, not $\Lambda$, so washout rates of equally intense rains can differ. This collision process involves different species and assumptions from the equilibrium partition above and is not part of the theorem.

## Depends on

- [Effective Henry's-law constant for dissociating atmospheric trace gases](../tropospheric-photochemistry-and-deposition/effective-henrys-law-constant-for-dissociating-gases.md)

## Proof depends on

- [Effective Henry's-law constant for dissociating atmospheric trace gases](../tropospheric-photochemistry-and-deposition/effective-henrys-law-constant-for-dissociating-gases.md)

## Sources

- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Sections 7.2 and 20.4 (in-cloud equilibrium) and Sections 20.3.1–20.3.2 (below-cloud washout)
- R. Sander, Compilation of Henry's law constants (version 4.0) for water as solvent, Atmos. Chem. Phys. 15 (2015), 4399–4981, [DOI:10.5194/acp-15-4399-2015](https://doi.org/10.5194/acp-15-4399-2015)
