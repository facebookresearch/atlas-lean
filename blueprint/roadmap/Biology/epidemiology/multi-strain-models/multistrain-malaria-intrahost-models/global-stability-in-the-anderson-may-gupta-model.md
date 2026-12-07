# Global stability in the Anderson-May-Gupta model

This page is about the original three-dimensional Anderson–May–Gupta model of the blood-stage malaria cycle. In this model, red blood cells are recruited at a constant rate and each invading merozoite is lost. The page asks under which condition on the parameters the endemic equilibrium attracts all infected initial states.

**Model.** Let $x$ be healthy red blood cells (RBC), $y$ parasitized RBC, and $m$ free merozoites:

$$
\begin{aligned}
\dot x &= \Lambda-\mu_xx - \beta xm,\\
\dot y &= \beta xm - \mu_yy,\\
\dot m &= r\mu_yy - \mu_mm - \beta xm,
\end{aligned}
$$

All parameters are positive, and they mean the following:

- $\Lambda$ is the constant recruitment rate of RBC.
- $\mu_x$, $\mu_y$ and $\mu_m$ are the death rates of RBC, parasitized RBC and free merozoites.
- $\beta$ is the contact rate between RBC and merozoites.
- $r$ is the number of merozoites released at the death of a parasitized RBC.

This is the one-stage case of the $k$-stage malaria model. In that case, the production of RBC is $f(x)=\Lambda$, so $\varphi(x)=\Lambda-\mu_xx$. Also $\alpha_1=\gamma_1=\mu_y$, and the loss term has $u=1$. The disease-free RBC level is $x^*=\Lambda/\mu_x$, and

$$
\mathcal R_0=\frac{r\beta x^*}{\mu_m+\beta x^*}.
$$

The endemic equilibrium is the equilibrium with $x,y,m>0$. Its RBC level is $\bar x=\mu_m/(\beta(r-1))$. The $x$-axis is the set of states with $y=m=0$.

**Theorem.** For $\varphi(x)=\Lambda-\mu_xx$ and the three-dimensional model, the endemic equilibrium is globally asymptotically stable (off the $x$-axis) whenever $\mathcal R_0>1$ and $\beta\Lambda\le(\sqrt r+\sqrt{r-1})^2\mu_x\mu_m$.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Proposition 2.3. Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; the locator refers to the arXiv version.
