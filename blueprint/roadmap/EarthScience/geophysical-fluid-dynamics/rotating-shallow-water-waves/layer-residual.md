# Residuals of the nonlinear rotating shallow-water equations

For gravity $g$, mean depth
$H$, Coriolis parameters $f_0$ and $\beta$, plane fields $\eta$ (surface elevation) and $u$, $v$
(eastward and northward velocity), and an amplitude $\varepsilon$: momentum and conservative mass
residuals at $h=H+\varepsilon\eta$, $u_\varepsilon=\varepsilon u$, $v_\varepsilon=\varepsilon v$, at
the point $(t,x,y)$: the vector with components $Du_\varepsilon-f(y)v_\varepsilon+g\,\partial_xh$,
$Dv_\varepsilon+f(y)u_\varepsilon+g\,\partial_yh$ and
$\partial_th+\partial_x(hu_\varepsilon)+\partial_y(hv_\varepsilon)$, where $f(y)=f_0+\beta y$,
$Dq=\partial_tq+u_\varepsilon\partial_xq+v_\varepsilon\partial_yq$ is
$\mathrm{materialDerivative}\,u_\varepsilon\,v_\varepsilon\,q$, and $\partial_t$, $\partial_x$,
$\partial_y$ are `partialT`, `partialX`, `partialY`. The nonlinear equations set all three
components to zero at $\varepsilon=1$.
