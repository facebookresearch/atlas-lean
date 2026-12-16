# Loop of Henle steady-state countercurrent multiplier model

Stephenson's central-core model represents the renal medulla as counterflowing descending and ascending limbs of the loop of Henle coupled to a collecting duct and a closed-tip vascular-interstitial central core.

**Definition.** Parametrize medullary depth from the corticomedullary junction ($x = 0$) to the papillary tip ($x = L > 0$). Consider three steady axial channels—descending Henle limb ($i = 1$, flow $F_{1v}(x) > 0$ toward $x = L$), ascending Henle limb ($i = 2$, flow $F_{2v}(x) < 0$ toward $x = 0$), and collecting duct ($i = 3$, flow $F_{3v}(x) \ge 0$ toward $x = L$)—surrounding a closed-tip central core ($i = 4$). Write $F_{iv}(x)$ for volume flows, $c_i(x) > 0$ for solute osmolalities, $F_{is}(x) = F_{iv}(x) c_i(x)$ for advective solute fluxes, with axial diffusion neglected in every tube, including the core (Stephenson's ideal case $D_{4M}=0$, p. 91; $D_{ik}=0$ outside the core, p. 89), $J_{iv}(x)$ for transmural water fluxes out of tube $i$ into the core, and $J_{is}(x)$ for transmural solute fluxes out of tube $i$ into the core. The **steady-state central-core countercurrent balance equations** on $[0, L]$ are

$$\frac{dF_{iv}}{dx} = -J_{iv}, \qquad \frac{dF_{is}}{dx} = -J_{is} \qquad (i = 1, 2, 3),$$

$$\frac{dF_{4v}}{dx} = \sum_{i=1}^3 J_{iv}, \qquad \frac{dF_{4s}}{dx} = \sum_{i=1}^3 J_{is},$$

with loop-turn continuity $F_{2v}(L) = -F_{1v}(L)$ and $c_2(L) = c_1(L)$, closed-tip core conditions $F_{4v}(L) = F_{4s}(L) = 0$, and cortical inflow boundary data $F_{1v}(0) > 0$, $F_{3v}(0) \ge 0$, $c_1(0) = c_3(0) = c_4(0) = c_0 > 0$. In Stephenson's idealized water-equilibrated central-core regime, the ascending limb is water-impermeable ($J_{2v} = 0$, so $F_2 := -F_{2v}(x) > 0$ is constant) with outward solute transport ($J_{2s} \ge 0$), while descending limb, collecting duct, and central core share common osmolality $c(x)$.

## Sources

- J. L. Stephenson, "Concentration of urine in a central core model of the renal counterflow system", *Kidney International* 2(2) (1972), 85–94 (steady-state central-core countercurrent balance equations), <https://doi.org/10.1038/ki.1972.75>.
- A. T. Layton and A. Edwards, *Mathematical Modeling in Renal Physiology*, Springer (2014), Chapter 3, "Urine Concentration", pp. 43–61, <https://doi.org/10.1007/978-3-642-27367-4_3>.
