# Holling II semi-coexistence global stability

This page asks when a state in which the predator lives on one prey alone, the other prey being absent, attracts every positive solution of a model in which a native prey and an invasive prey, which do not compete directly, share one predator with a saturating (Holling type II) response.

**Setting.** Two prey species that do not compete directly, a native prey $u$ and an invasive prey $v$, share a predator $w$:

$$\dot u=u\Bigl(1-\frac u{K_1}\Bigr)-wf_1(u),\qquad \dot v=v\Bigl(1-\frac v{K_2}\Bigr)-wf_2(v),\qquad \dot w=w\bigl(\beta_1f_1(u)+\beta_2f_2(v)-\theta\bigr),$$

with positive initial data $(u_0,v_0,w_0)$, carrying capacities $K_i>0$, conversion efficiencies $\beta_i>0$ and predator mortality $\theta>0$. The functional responses are Holling type II, with capture rates $\gamma_i>0$ (the rate at which the predator captures prey $i$) and handling times $h_i>0$. Let $L_i=\beta_if_i(K_i)$, the predator's growth rate on prey $i$ at carrying capacity. An equilibrium is globally asymptotically stable when it is stable and every solution with positive initial data converges to it.

**Theorem 2.2 (Holling type II).** Let $f_i(s)=\gamma_is/(1+\gamma_ih_is)$, so $L_i=\beta_i\gamma_iK_i/(1+\gamma_ih_iK_i)$, and put $\lambda_i=1/(\gamma_ih_i)$. For $0<\theta<L_1$ the semi-coexistence state $Q_1=(u_{Q_1},0,w_{Q_1})$ (prey $v$ excluded) has

$$u_{Q_1}=\frac{\theta}{(\beta_1-h_1\theta)\gamma_1},\qquad w_{Q_1}=\frac{\beta_1(L_1-\theta)}{\gamma_1f_1(K_1)(\beta_1-h_1\theta)^2},$$

and $Q_2=(0,v_{Q_2},w_{Q_2})$ (prey $u$ excluded) is given symmetrically for $0<\theta<L_2$, that is

$$v_{Q_2}=\frac{\theta}{(\beta_2-h_2\theta)\gamma_2},\qquad w_{Q_2}=\frac{\beta_2(L_2-\theta)}{\gamma_2f_2(K_2)(\beta_2-h_2\theta)^2}.$$

Let $(u_0,v_0,w_0)$ be the initial data.
1. If $0<\theta<L_1$ and $(K_1,K_2)\in\Lambda_1:=\{K_1\le\lambda_1+u_{Q_1},\ K_2/f_2(K_2)\le w_{Q_1}\}$, with equality in the second condition allowed only when $v_0\le K_2$, then $Q_1$ is globally asymptotically stable.
2. If $0<\theta<L_2$ and $(K_1,K_2)\in\Lambda_2:=\{K_2\le\lambda_2+v_{Q_2},\ K_1/f_1(K_1)\le w_{Q_2}\}$, with equality in the second condition allowed only when $u_0\le K_1$, then $Q_2$ is globally asymptotically stable.

## Sources

- Y. Lou, W. Tao, Z.-A. Wang, "Effects and biological consequences of the predator-mediated apparent competition I: ODE models", *Journal of Mathematical Biology* 91(5) (2025), 47, Theorem 2.2 (i) and (ii), <https://doi.org/10.1007/s00285-025-02286-x> (preprint arXiv:2502.00410).
