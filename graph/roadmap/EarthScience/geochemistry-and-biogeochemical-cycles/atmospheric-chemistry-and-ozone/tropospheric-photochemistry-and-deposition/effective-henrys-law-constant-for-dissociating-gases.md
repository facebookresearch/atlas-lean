# Effective Henry's-law constant for dissociating atmospheric trace gases

For a gas that dissolves and dissociates twice in water with acid constants $K_{a1}, K_{a2} > 0$, the total dissolved concentration at fixed hydrogen-ion concentration $h > 0$ is $C_{\mathrm{tot}} = H^{*}(h)\,p_g$ with $H^{*}(h) = H(1 + K_{a1}/h + K_{a1}K_{a2}/h^2)$, which exceeds $H$ and increases strictly with pH.

**Setting.** Let a trace gas $A$ (for example $\mathrm{CO_2}$ or $\mathrm{SO_2}$) at partial pressure $p_g \ge 0$ be in equilibrium with a dilute aqueous solution at fixed temperature. Write $\mathrm{H_2A^{*}}$ for the undissociated dissolved pool (for $\mathrm{CO_2}$, $\mathrm{CO_2^{*}} = \mathrm{CO_2(aq)} + \mathrm{H_2CO_3}$; for $\mathrm{SO_2}$, $\mathrm{SO_2 \cdot H_2O}$), and $\mathrm{HA^-}$ and $\mathrm{A^{2-}}$ for its singly and doubly dissociated forms (bicarbonate and carbonate, or bisulfite and sulfite). Take as hypotheses the three equilibrium relations

$$
[\mathrm{H_2A^{*}}] = H p_g, \qquad [\mathrm{HA^-}] = \frac{K_{a1}[\mathrm{H_2A^{*}}]}{h}, \qquad [\mathrm{A^{2-}}] = \frac{K_{a2}[\mathrm{HA^-}]}{h},
$$

with Henry's-law constant $H > 0$ (in $\mathrm{mol\,L^{-1}\,atm^{-1}}$) and apparent acid dissociation constants $K_{a1}, K_{a2} > 0$ (in $\mathrm{mol\,L^{-1}}$), where $h = [\mathrm{H^+}] > 0$ (in $\mathrm{mol\,L^{-1}}$) is set by the solution as a whole and is treated here as an independent variable; pure water, where $h$ is itself determined by the dissolved gas, is treated on the rainwater pH page. Activity coefficients are taken as one, and $\mathrm{pH} = -\log_{10}(h/(1\,\mathrm{mol\,L^{-1}}))$.

**Theorem.** The total dissolved concentration $C_{\mathrm{tot}} = [\mathrm{H_2A^{*}}] + [\mathrm{HA^-}] + [\mathrm{A^{2-}}]$ satisfies

$$
C_{\mathrm{tot}} = H^{*}(h)\, p_g, \qquad H^{*}(h) = H\left(1 + \frac{K_{a1}}{h} + \frac{K_{a1}K_{a2}}{h^2}\right).
$$

The effective constant $H^{*}$ is strictly decreasing in $h$, hence strictly increasing in pH; it satisfies $H^{*}(h) > H$ for every $h > 0$, $H^{*}(h)/H \to 1$ as $h \to \infty$, and $H^{*}(h)\,h^2/(HK_{a1}K_{a2}) \to 1$ as $h \to 0$. If $p_g > 0$, the fractions of the dissolved gas in the three forms are $\alpha_0 = H/H^{*}(h)$, $\alpha_1 = \alpha_0K_{a1}/h$ and $\alpha_2 = \alpha_0K_{a1}K_{a2}/h^2$, independent of $p_g$.

*Proof.* Substituting the equilibrium relations gives $[\mathrm{HA^-}] = HK_{a1}p_g/h$ and $[\mathrm{A^{2-}}] = HK_{a1}K_{a2}p_g/h^2$, and adding the three terms gives the formula. Its derivative $dH^{*}/dh = -H(K_{a1}/h^2 + 2K_{a1}K_{a2}/h^3)$ is negative for $h > 0$. The two added terms are positive, which gives $H^{*} > H$, and the limits follow by inspection. For $p_g > 0$, $C_{\mathrm{tot}} > 0$, and each $\alpha_i$ is the corresponding term divided by $C_{\mathrm{tot}}$; at $p_g = 0$ all concentrations vanish and the same coefficients serve only as limiting fractions.

At $298\,\mathrm{K}$, Seinfeld and Pandis list $H \approx 3.4 \times 10^{-2}$, $K_{a1} \approx 4.3 \times 10^{-7}$ and $K_{a2} \approx 4.7 \times 10^{-11}$ for $\mathrm{CO_2}$ (with $K_{a1}$ the apparent constant of $\mathrm{CO_2^{*}}$), and $H \approx 1.23$, $K_{a1} \approx 1.3 \times 10^{-2}$ and $K_{a2} \approx 6.6 \times 10^{-8}$ for $\mathrm{SO_2}$ (units as above). So at cloud-water pH between about $3$ and $6$, dissociation multiplies the solubility of $\mathrm{SO_2}$ by a factor between roughly $10$ and $10^4$, while that of $\mathrm{CO_2}$ barely changes below pH $5$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Sections 7.2, 7.3.2 and 7.3.3
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Sections 6.5.2 and 13.1; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
