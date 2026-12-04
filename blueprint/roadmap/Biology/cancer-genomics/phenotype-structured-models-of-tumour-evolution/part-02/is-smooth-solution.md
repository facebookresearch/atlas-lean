# Smooth solution of the multiphase Cahn–Hilliard–Darcy system

On a time set $I$ and a
spatial set $\Omega$: the fields $v_k$, $p$, $\varphi_i$, $\mu_i$ and $\sigma_m$ are
`ContDiff ℝ ∞` as functions of $(t, x) \in \mathbb R \times \mathbb R^d$, and for $t \in I$ and
$x \in \Omega$,

* $\sum_i \varphi_i = 1$;
* $\operatorname{div} v = \sum_i U_i(\varphi, \sigma)$;
* $v_k = -K \partial_k p +
  K \sum_i \partial_k \varphi_i\,(\mu_i - (N_{,\varphi})_i(\varphi, \sigma))$;
* $\partial_t \varphi_i + \sum_k \partial_k(\varphi_i v_k)
  = \sum_k \partial_k (C \nabla(\mathbb P\mu))_{ik} + U_i(\varphi, \sigma)$;
* $\mu_i = B (a_{,\varphi})_i(\varphi, \nabla\varphi) -
  B \sum_k \partial_k (a_{,\nabla\varphi})_{ik}(\varphi, \nabla\varphi) +
  A\,\partial_i \Psi(\varphi) + (N_{,\varphi})_i(\varphi, \sigma)$;
* $\partial_t \sigma_m + \sum_k \partial_k(\sigma_m v_k)
  = \sum_k \partial_k (D \nabla N_{,\sigma})_{mk} + S_m(\varphi, \sigma)$.

## Sources

- H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018), arXiv:1701.06656v1, Eqs. (2.2) and (2.35a)–(2.35e).
