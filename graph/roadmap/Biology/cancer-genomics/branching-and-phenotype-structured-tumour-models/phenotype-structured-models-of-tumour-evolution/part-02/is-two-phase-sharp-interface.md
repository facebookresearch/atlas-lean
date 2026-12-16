# Two-phase sharp-interface conditions

At a point of the interface $\Gamma$ between the
host phase (traces $H$) and the tumour phase (traces $T$), with unit normal $\nu$ pointing from
$H$ into $T$, normal velocity $\mathcal V$, mean curvature $\kappa$, constant $\beta$, surface
tension $\gamma$ = `surfaceTension`, reduced mobility $m$, nutrient mobility $n$ and constants
$\chi_\sigma, \chi_\varphi$, where $m$ and $n$ are evaluated at the bulk values $\tilde\varphi = 1$
in $T$ and $\tilde\varphi = -1$ in $H$, and $[f]^T_H = f_T - f_H$:

* $[v]^T_H \cdot \nu = 0$, $[\tilde\mu]^T_H = 0$, $[p]^T_H = \beta \gamma \kappa$ and
  $[\sigma]^T_H = 2 \chi_\varphi / \chi_\sigma$;
* $\beta \gamma \kappa = 2 \tilde\mu_T + \frac{\chi_\sigma}2 [\sigma^2]^T_H$;
* $2 (-\mathcal V + v_H \cdot \nu) = [m(\tilde\varphi) \nabla\tilde\mu]^T_H \cdot \nu$;
* $(-\mathcal V + v_H \cdot \nu) [\sigma]^T_H
  = \chi_\sigma [n(\tilde\varphi)\nabla\sigma]^T_H \cdot \nu$.

With Lean's $x / 0 = 0$, the nutrient jump condition reads $[\sigma]^T_H = 0$ when
$\chi_\sigma = 0$.

## Sources

- H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018), arXiv:1701.06656v1, Section 3.3, Eq. (3.38).
