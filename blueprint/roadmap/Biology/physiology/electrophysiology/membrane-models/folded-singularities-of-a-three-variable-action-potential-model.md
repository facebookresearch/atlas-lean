# Folded singularities of a three-variable action-potential model

**Model.** The three-variable cardiac action-potential model used by the source is

$$C_m\frac{dV}{dt} = -G_{Ca}\,d_\infty(V)\,f\,(V - E_{Ca}) - G_K\,x\,(V - E_K) =: h(V, f, x), \qquad \frac{df}{dt} = \frac{f_\infty(V) - f}{\tau_f} =: g_1(V, f, x), \qquad \frac{dx}{dt} = \frac{x_\infty(V) - x}{\tau_x} =: g_2(V, f, x),$$

with $y_\infty(V) = 1/\big(1 + e^{(V - VT_y)/k_y}\big)$ for $y = d, f, x$. The default parameter values are
$C_m = 1$, $E_{Ca} = 100$, $G_{Ca} = 0.025$, $E_K = -80$, $G_K = 0.04$, $VT_f = -20$, $k_f = 8.6$, $\tau_f = 80$,
$VT_x = -40$, $k_x = -5$, $\tau_x = 300$, $VT_d = -35$ and $k_d = -6.24$ (units of $\mu$F/cm², mV, mS/cm² and ms).
Table 1 prints the unit of $k_d$ as "-mV" rather than "mV"; this page records the value $-6.24$ as printed and
does not resolve the extra sign in the unit. For the model family, this page requires $C_m,\tau_f,\tau_x>0$ and
$k_d,k_f,k_x\ne0$, so the time derivatives and sigmoid formulas are defined; these are page restrictions satisfied by the default values.
The source takes this model from earlier work. What this page defines is the source's (1, 2)-fast–slow analysis of
it, in which $V$ is fast and both $f$ and $x$ are slow.

**Critical manifold and folds.** In the singular limit $C_m \to 0$ the layer problem is
$dV/d\tau = h(V, f, x)$, $df/d\tau = dx/d\tau = 0$ with $\tau = t/C_m$. Its equilibrium set is the critical manifold
$C_0 = \{(V, f, x) : h(V, f, x) = 0\}$. Where $V \ne E_{Ca}$ this is the graph

$$f = f(V, x) = -\frac{G_K\,x\,(V - E_K)}{G_{Ca}\,d_\infty(V)\,(V - E_{Ca})}.$$

The source writes this graph without excluding $V = E_{Ca}$; the restriction is added here because the quotient is
undefined there. Assume $G_{Ca} > 0$, $G_K > 0$ and $E_{Ca} \ne E_K$ (all met by the default values). Since $d_\infty > 0$, the graph
is then all of $C_0 \cap \{V \ne E_{Ca}\}$. At $V = E_{Ca}$ one has $h = -G_K\,x\,(E_{Ca} - E_K)$, which vanishes
exactly when $x = 0$. So $C_0$ is the union of the graph and the line $\{V = E_{Ca},\ x = 0\}$ (any $f$), which the
graph omits.

The attracting sheets of $C_0$ are where $\partial h/\partial V < 0$ and the repelling sheet is where
$\partial h/\partial V > 0$. The fold curves are
$F = \{h = 0,\ \partial h/\partial V = 0,\ \partial^2 h/\partial V^2 \ne 0\}$.

**Reduced and desingularized systems.** On $C_0$ the slow flow is $0 = h$, $df/dt = g_1$, $dx/dt = g_2$. The
analysis below uses the chart $\{V \ne E_{Ca}\}$, in which $C_0$ is the graph $f = f(V, x)$ and $(V, x)$ are
coordinates on it; all functions of $(V, f, x)$ are evaluated at $f = f(V, x)$, and the line $\{V = E_{Ca},\ x = 0\}$
is outside the chart. Differentiating $h = 0$ along solutions, the slow flow in this chart reads

$$-\frac{\partial h}{\partial V}\frac{dV}{dt} = \frac{\partial h}{\partial f}g_1 + \frac{\partial h}{\partial x}g_2, \qquad \frac{dx}{dt} = g_2,$$

which determines $dV/dt$ only where $\partial h/\partial V \ne 0$, excluding the fold curves and any more degenerate zeros. There,
introduce a new time $t_d$ by $dt/dt_d = -\partial h/\partial V$, evaluated along the solution (a state-dependent time
change, not a constant rescaling). This gives the desingularized system

$$\frac{dV}{dt_d} = \frac{\partial h}{\partial f}g_1 + \frac{\partial h}{\partial x}g_2, \qquad \frac{dx}{dt_d} = -\frac{\partial h}{\partial V}g_2 .$$

Its right-hand side is a smooth vector field on the whole chart, fold curves included; on the folds it is defined by
this formula (the formal extension used in the source), not by a time change. Away from the folds its orbits are those
of the slow flow, with the same direction on the attracting sheets and reversed direction on the repelling sheet.

**Folded singularities.** Two types of equilibria considered here in the chart $\{V \ne E_{Ca}\}$ are ordinary
and folded singularities; no exhaustive classification of degenerate points is asserted. The ordinary singularities,
with $h = g_1 = g_2 = 0$, are equilibria of the full model. The folded singularities lie on a fold curve and satisfy
$\frac{\partial h}{\partial f}g_1 + \frac{\partial h}{\partial x}g_2 = 0$. A folded singularity $p_* = (V_*, x_*)$
is a *folded node*, *folded saddle* or *folded focus* when the eigenvalues $\lambda_1, \lambda_2$ of the Jacobian of
the desingularized system at $p_*$ are, respectively, real with $\lambda_1\lambda_2 > 0$, real with
$\lambda_1\lambda_2 < 0$, or nonreal complex conjugates.

**Findings.** The source finds, by computation for the default parameters, that the desingularized system has a
folded node. It then explains early afterdepolarizations as mixed-mode oscillations organized by that folded node
(through the theory of twisted slow manifolds near folded nodes) together with a global return mechanism, and it
traces the boundaries of the region with early afterdepolarizations in parameter space by continuation. These are
numerical findings for this model at the stated parameters, not general theorems.

## Depends on

## Proof depends on

## Sources

- P. Kügler, A. H. Erhardt and M. A. K. Bulelzai, "Early afterdepolarizations in cardiac action potentials as mixed
  mode oscillations due to a folded node singularity", *PLOS ONE* 13(12) (2018), e0209498,
  <https://doi.org/10.1371/journal.pone.0209498>; published version (publisher PDF), read from rendered page images of that PDF: Eq. (1) on p. 3, the
  steady-state functions and Table 1 on p. 4, Eqs. (3)–(7) on p. 5, Eqs. (8)–(10) on p. 7, Eq. (11) on p. 8, and the
  Results section (pp. 7–8) with Fig. 2 (p. 6).
