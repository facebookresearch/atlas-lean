# Holling II coexistence global stability

This page asks when a state in which both prey and the predator are present attracts every positive solution of a model in which a native prey and an invasive prey, which do not compete directly, share one predator with a saturating (Holling type II) response.

**Setting.** Two prey species that do not compete directly, a native prey $u$ and an invasive prey $v$, share a predator $w$:

$$\dot u=u\Bigl(1-\frac u{K_1}\Bigr)-wf_1(u),\qquad \dot v=v\Bigl(1-\frac v{K_2}\Bigr)-wf_2(v),\qquad \dot w=w\bigl(\beta_1f_1(u)+\beta_2f_2(v)-\theta\bigr),$$

with positive initial data, carrying capacities $K_i>0$, conversion efficiencies $\beta_i>0$ and predator mortality $\theta>0$. The functional responses are Holling type II, with capture rates $\gamma_i>0$ (the rate at which the predator captures prey $i$) and handling times $h_i>0$. Let $L_i=\beta_if_i(K_i)$, the predator's growth rate on prey $i$ at carrying capacity, and $L=L_1+L_2$. A coexistence equilibrium $Q_*=(u_*,v_*,w_*)$ is an equilibrium of the system with $u_*,v_*,w_*>0$; a coexistence equilibrium need not exist for $\theta<L$. An equilibrium is globally asymptotically stable when it is stable and every solution with positive initial data converges to it.

**Theorem 2.2 (Holling type II).** Let $f_i(s)=\gamma_is/(1+\gamma_ih_is)$, so $L_i=\beta_i\gamma_iK_i/(1+\gamma_ih_iK_i)$, and put $\lambda_i=1/(\gamma_ih_i)$. If $0<\theta<L$, a coexistence equilibrium $Q_*=(u_*,v_*,w_*)$ exists, and $(K_1,K_2)\in\Lambda_*:=\{K_1\le\lambda_1+u_*,\ K_2\le\lambda_2+v_*\}$, then $Q_*$ is globally asymptotically stable.

## Sources

- Y. Lou, W. Tao, Z.-A. Wang, "Effects and biological consequences of the predator-mediated apparent competition I: ODE models", *Journal of Mathematical Biology* 91(5) (2025), 47, Theorem 2.2 (iii), <https://doi.org/10.1007/s00285-025-02286-x> (preprint arXiv:2502.00410).
