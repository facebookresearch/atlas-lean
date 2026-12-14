# Singular perturbation parameter for autocatalytic zymogen activation

In intermolecular autocatalytic zymogen activation (IAZA), the active enzyme $E$ binds the zymogen $Z$ to form a complex $C$, which releases a second enzyme molecule: $Z+E\rightleftharpoons C\to2E$, with positive rate constants $k_1,k_{-1},k_2$. Let $w$ be the amount of zymogen converted and $c$ the amount of complex. Mass action gives

$$
\dot z=-k_1ez+k_{-1}c,\qquad \dot c=k_1ez-(k_{-1}+k_2)c,\qquad \dot e=-k_1ez+(k_{-1}+2k_2)c,\qquad \dot w=k_2c,
$$

with conservation laws $z+e+2c=E_T:=z_0+e_0$ and $z+c+w=z_0$ for constants $z_0, e_0 \ge 0$, which fix the conservation class; the initial point $(w(0), c(0))$ may be any point. In the $(w,c)$ variables the complex equation factors as $\dot c=k_1(c-h^-(w))(c-h^+(w))$, where $h^-\le h^+$ are the two $c$-nullcline branches; $c=h^-(w)$ is the quasi-steady-state (QSS) manifold. Let $K_M=(k_{-1}+k_2)/k_1$, $K=k_2/k_1$, and

$$
\varphi=\begin{cases}\sqrt{K_M(K_M+2E_T)}, & e_0\le z_0,\\ \sqrt{(K_M+E_T)^2-4e_0z_0}, & z_0<e_0,\end{cases}
\qquad
\lambda_Z=\begin{cases}\tfrac12\big(K_M+E_T-\sqrt{K_M(K_M+2E_T)}\big), & e_0<z_0,\\ \tfrac12\big(K_M+E_T-\sqrt{(K_M+E_T)^2-4e_0z_0}\big), & z_0\le e_0.\end{cases}
$$

Let

$$
\Lambda=\{(w,c)\in\mathbb R_{\ge0}^2:\ c\le E_T/2,\ c\le e_0+w,\ c\le z_0-w\},\qquad \Lambda^*=\Lambda\cap\{(w,c):\ c\le\lambda_Z\}.
$$

**Proposition.** For every solution starting in $\Lambda^*$, the distance $\mathcal E_Z=c-h^-(w)$ to the QSS manifold satisfies, for every $t\ge0$,

$$
\mathcal E_Z^2(t)\le\mathcal E_Z^2(0)\,e^{-k_1\varphi t}+\varepsilon^2\lambda_Z^2,\qquad
\varepsilon:=\frac{E_T}{K_M+E_T}\cdot\frac{K}{\varphi}.
$$

## Remarks

The source's claims beyond the statement above. In the abstract of the published article, Eilertsen, Tyczynska and Schnell write that they "derive the appropriate “$\varepsilon$” whose magnitude regulates the validity of the QSS reduction employed in the reported experimental procedures", that "[t]he phase plane exhibits a dynamic transcritical bifurcation point in a particular singular limit", and that "[t]he existence of such a bifurcation is relevant because the critical manifold loses normal hyperbolicity and classical Fenichel theory is inapplicable".

## Sources

- Justin Eilertsen, Malgorzata Anna Tyczynska and Santiago Schnell, "Hunting $\varepsilon$: The Origin and Validity of Quasi-Steady-State Reductions in Enzyme Kinetics", *SIAM Journal on Applied Dynamical Systems* 20 (2021), 2450–2481, <https://doi.org/10.1137/20m135073x>. Preprint version: arXiv:2109.03957 (2021), Section 2 (mass-action equations and conservation laws), Section 4 (Proposition 1, Eq. (epsL)), Section 5 (Proposition 2), <https://doi.org/10.48550/arXiv.2109.03957>.
