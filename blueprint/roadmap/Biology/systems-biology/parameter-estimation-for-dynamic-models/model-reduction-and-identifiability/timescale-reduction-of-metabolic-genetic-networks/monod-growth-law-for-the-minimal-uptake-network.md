# Monod growth law for the minimal uptake network

This page is about the smallest metabolic–genetic network: one nutrient is taken up into one metabolite, and that metabolite is made into one gene product that is also the enzyme. It asks which growth law the long-timescale approximation of this network gives when uptake follows Michaelis–Menten kinetics.

**Setting.** The nutrient $Y$ (molar amount) has the concentration $y = Y/\vartheta_e$, where $\vartheta_e$ is the extracellular volume. The intracellular metabolite $X$ (molar amount) has the concentration $x = X/\vartheta_c(t,P)$, where $\vartheta_c(t,P)$ is the cellular volume. The gene product $P$ is the biomass and acts as the enzyme. The minimal network has the uptake reaction $Y \to X$ with rate $V_y = P f_y(y)$ and the biomass reaction $\alpha X \to P$ with rate $V_p = P f_p(x)$, where $f_y$ and $f_p$ are kinetic terms, $\alpha$ is the metabolite cost of biomass (a large stoichiometric coefficient) and the small dimensionless factor $\varepsilon$ scales the biomass reaction. A dot is the derivative with respect to the original time $t$. The long-timescale approximation of the network (metabolism in quasi steady state) is $\dot Y = -V_y$, $\dot P = \varepsilon V_p$, together with the quasi-steady-state constraint $V_y = \alpha\varepsilon V_p$. In the Michaelis–Menten uptake rate, $k_{\mathrm{cat}}$ is the turnover number and $K_m$ the Michaelis constant.

**Proposition (Monod law).** In the minimal network $Y \to X$ (rate $V_y = P f_y(y)$) and $\alpha X \to P$ (rate $V_p = P f_p(x)$), if uptake is Michaelis–Menten, $V_y = k_{\mathrm{cat}}Py/(K_m + y)$, then the long-timescale approximation is the Monod growth model

$$\dot Y = -\frac{1}{\varrho}\mu(y)P, \qquad \dot P = \mu(y)P, \qquad \mu(y) = \frac{\mu_{\max}y}{K_y + y},$$

with substrate $Y$, biomass $P$, yield coefficient $\varrho = 1/\alpha > 0$, half-saturation $K_y = K_m$ and maximal growth rate $\mu_{\max} = k_{\mathrm{cat}}/\alpha$. The empirical Monod law thus follows from Michaelis–Menten uptake plus timescale separation and growth optimality.

## Proof sketch

For the minimal network the quasi steady state is $V_y = \alpha\varepsilon V_p$, i.e. biomass production is limited by uptake, so $V_p = \frac{1}{\alpha\varepsilon}\frac{k_{\mathrm{cat}}y}{K_m + y}P$. Then $\dot P = \varepsilon V_p = \frac{k_{\mathrm{cat}}}{\alpha}\frac{y}{K_m + y}P$, which is proportional to $P$ with a saturating per-biomass rate: exactly $\mu(y)P$ with $\mu_{\max} = k_{\mathrm{cat}}/\alpha$ and $K_y = K_m$. Substrate is consumed at the uptake rate, $\dot Y = -V_y = -\alpha\mu(y)P$, which is the biomass rate divided by the yield $\varrho = 1/\alpha$.

## Sources

- Steffen Waldherr, Diego A. Oyarzún and Alexander Bockmayr, "Dynamic optimization of metabolic networks coupled with gene expression", *Journal of Theoretical Biology* 365 (2015), 469–485, <https://doi.org/10.1016/j.jtbi.2014.10.035>. Preprint version: arXiv:1309.4936 (2013), Proposition 2 (the Monod-model proposition) and its proof in the appendix on the equivalence with the Monod model, <https://doi.org/10.48550/arXiv.1309.4936>.
