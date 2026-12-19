# Peak warming at the stationary point when warming is linear in cumulative emissions

Let $\varepsilon,\zeta,\gamma,\phi,\varphi,\eta$ be positive reals with $\eta\ne1$, and let $n<\rho$ and $g$ be reals. Let $\tilde g,\vartheta,t^\ast,T^\ast$ be reals with $\tilde g=g$ and $\vartheta=0$, and let $S:\mathbb R\to\mathbb R$ be a function. Write $S'(t)$ for the derivative of $S$ at $t$ where it exists, and $S'(t)=0$ at every $t$ where $S$ is not differentiable, and write $S''(t^\ast)$ for the derivative of this function $S'$ at $t^\ast$. Suppose $S$ has derivative $0$ at $t^\ast$ and $S'$ has derivative $0$ at $t^\ast$. Write

$$
a=\rho-n+(\eta-1)\tilde g,\qquad b=\frac{\varepsilon^2\zeta^2\gamma}{(\rho-n+\varepsilon)(\varepsilon+\vartheta)\varphi},\qquad c=\frac{a\phi}{\varphi},
$$

and suppose that at $t^\ast$

$$
S''(t^\ast)=a\,S'(t^\ast)+b\,S(t^\ast)-c,\qquad T^\ast=\frac{\varepsilon\zeta\,S(t^\ast)}{\varepsilon+\vartheta}.
$$

Then

$$
S(t^\ast)=\frac{\rho-n+\varepsilon}{\varepsilon}\cdot\frac{[\rho-n+(\eta-1)g]\,\phi}{\zeta^2\gamma},\qquad
T^\ast=\zeta S(t^\ast)=\frac{\rho-n+\varepsilon}{\varepsilon}\cdot\frac{[\rho-n+(\eta-1)g]\,\phi}{\zeta\gamma}.
$$

Moreover, let $W(\phi,\zeta,\gamma,\varphi)=\zeta c_0/b_0$, where $c_0=[\rho-n+(\eta-1)g]\phi/\varphi$ and $b_0=\varepsilon^2\zeta^2\gamma/((\rho-n+\varepsilon)\varepsilon\varphi)$ are $c$ and $b$ with $\tilde g=g$ and $\vartheta=0$. Then $W(\phi,\zeta,\gamma,\varphi)=T^\ast$; replacing $\varphi$ by any positive value leaves $W$ equal to $T^\ast$; for every $r>0$, replacing $\phi$ by $r\phi$ gives $rT^\ast$, while replacing $\zeta$ by $r\zeta$, or $\gamma$ by $r\gamma$, gives $T^\ast/r$; and if $T^\ast>0$ and $r>1$, the first of these is strictly larger than $T^\ast$ and the other two are strictly smaller. Finally, for every $e>0$,

$$
\left|\frac{\rho-n+e}{e}-1\right|=\frac{\rho-n}{e},
$$

and $(\rho-n+e)/e\to1$ as $e\to\infty$.

## Remarks

The source's claims beyond the statement above. In the climate–economy model of Dietz and Venmans, warming $T$ and cumulative CO₂ emissions $S$ evolve by $\dot T=\varepsilon(\zeta S-T)$ and $\dot S=E$, with $\zeta$ the transient climate response to cumulative emissions, $\varepsilon$ an adjustment rate and $E$ the flow of emissions (Dietz and Venmans, 2019, Section 2, equations (2)–(3), p. 111). Output carries the damage and abatement factor $\exp(-\tfrac{\gamma}{2}T^2+\phi E-\tfrac{\varphi}{2}E^2)$, and a planner maximises discounted utility $\int_0^\infty e^{(n-\rho)t}u(c)\,dt$ with $u(c)=c^{1-\eta}/(1-\eta)$ (Dietz and Venmans, 2019, Section 2, equations (4)–(6), p. 112). Under Assumptions 1 and 2, which hold the marginal welfare cost of warming and the growth rate of cumulative emissions constant over short periods, together with the assumptions that the economy stays approximately on a balanced growth path, with constant growth rate $\tilde g$ of output per capita net of climate damages and abatement costs and a constant savings rate, and that initial capital per effective worker is close to its steady state, the planner's first-order conditions reduce to the linear equation for $S$ and the relation for $T$ assumed above (Dietz and Venmans, 2019, Section 2.2, pp. 112–113; Section 3, Assumptions 1 and 2 and equations (16)–(27), pp. 115–116). The source calls $T^\ast$ optimal peak warming (Dietz and Venmans, 2019, Proposition 1, equation (28), p. 116). It notes that peak warming is independent of the parameter $\varphi$ that governs the slope of the marginal abatement cost function (Dietz and Venmans, 2019, Section 3.1, p. 117). For its central values $\varepsilon=0.5$ and $\rho-n=0.006$, the delay factor $(\rho-n+\varepsilon)/\varepsilon$ is $1.012$ (Dietz and Venmans, 2019, Section 3.1, pp. 116–117).

## Related topics

- [Solutions of the cumulative-emissions equation](solutions-of-the-cumulative-emissions-equation-and-the-stable-transition.md)

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Section 2 (equations (2)–(10), the balanced-growth assumption), Section 3 (necessary conditions (12)–(15), Assumptions 1 and 2, equations (16)–(27)), Proposition 1 (equation (28)) and Table 3.
