# Folded singularities of a three-variable action-potential model

**Model.** The three-variable cardiac action-potential model used by the source is

$$C_m\frac{dV}{dt} = -G_{Ca}\,d_\infty(V)\,f\,(V - E_{Ca}) - G_K\,x\,(V - E_K) =: h(V, f, x), \qquad \frac{df}{dt} = \frac{f_\infty(V) - f}{\tau_f} =: g_1(V, f, x), \qquad \frac{dx}{dt} = \frac{x_\infty(V) - x}{\tau_x} =: g_2(V, f, x),$$

with $y_\infty(V) = 1/\big(1 + e^{(V - VT_y)/k_y}\big)$ for $y = d, f, x$. For the model family, this page requires $C_m,\tau_f,\tau_x>0$ and
$k_d,k_f,k_x\ne0$, so the time derivatives and sigmoid formulas are defined; these are page restrictions.
The source takes this model from earlier work. What this page defines is the source's (1, 2)-fast–slow analysis of
it, in which $V$ is fast and both $f$ and $x$ are slow.

**Critical manifold and folds.** In the singular limit $C_m \to 0$ the layer problem is
$dV/d\tau = h(V, f, x)$, $df/d\tau = dx/d\tau = 0$ with $\tau = t/C_m$. Its equilibrium set is the critical manifold
$C_0 = \{(V, f, x) : h(V, f, x) = 0\}$. The source writes $C_0$ as the graph (its Eq. (11))

$$f = f(V, x) = -\frac{G_K\,x\,(V - E_K)}{G_{Ca}\,d_\infty(V)\,(V - E_{Ca})};$$

this page uses the graph with $G_{Ca} > 0$ and only where $V \ne E_{Ca}$, where the quotient
is defined (page restrictions).

The attracting part of $C_0$ is where $\partial h/\partial V < 0$ and the repelling part is where
$\partial h/\partial V > 0$. The fold curves are
$F = \{h = 0,\ \partial h/\partial V = 0,\ \partial^2 h/\partial V^2 \ne 0\}$.

**Reduced and desingularized systems.** On $C_0$ the slow flow is $0 = h$, $df/dt = g_1$, $dx/dt = g_2$. The
analysis below uses the chart $\{V \ne E_{Ca}\}$, in which $C_0$ is the graph $f = f(V, x)$ and $(V, x)$ are
coordinates on it; all functions of $(V, f, x)$ are evaluated at $f = f(V, x)$. In this chart the slow flow is written as

$$-\frac{\partial h}{\partial V}\frac{dV}{dt} = \frac{\partial h}{\partial f}g_1 + \frac{\partial h}{\partial x}g_2, \qquad \frac{dx}{dt} = g_2,$$

which is singular at the fold curves. The source removes this singularity by a rescaling of time (its printed formula
for the rescaling is not adopted here) and obtains the desingularized system

$$\frac{dV}{dt_d} = \frac{\partial h}{\partial f}g_1 + \frac{\partial h}{\partial x}g_2, \qquad \frac{dx}{dt_d} = -\frac{\partial h}{\partial V}g_2 ,$$

defined on the chart, fold curves included.

**Folded singularities.** Two types of equilibria considered here in the chart $\{V \ne E_{Ca}\}$ are ordinary
and folded singularities; no exhaustive classification of degenerate points is asserted. The ordinary singularities
are the points of the chart with $h = g_1 = g_2 = 0$. The folded singularities lie on a fold curve and satisfy
$\frac{\partial h}{\partial f}g_1 + \frac{\partial h}{\partial x}g_2 = 0$. A folded singularity $p_* = (V_*, x_*)$
is a *folded node*, *folded saddle* or *folded focus* when the eigenvalues $\lambda_1, \lambda_2$ of the Jacobian of
the desingularized system at $p_*$ are, respectively, real with $\lambda_1\lambda_2 > 0$, real with
$\lambda_1\lambda_2 < 0$, or complex conjugates (the source writes $\lambda_1, \lambda_2 \in \mathbb{C}$ with
$\bar\lambda_1 = \lambda_2$; this page reads the focus case as nonreal, so that the three cases are disjoint).

## Remarks

Background from the source, not part of the definition.

The source obtains the slow-flow form by differentiating $h = 0$ along solutions, and notes that the ordinary
singularities are also equilibria of the full model.

The default parameter values are
$C_m = 1$, $E_{Ca} = 100$, $G_{Ca} = 0.025$, $E_K = -80$, $G_K = 0.04$, $VT_f = -20$, $k_f = 8.6$, $\tau_f = 80$,
$VT_x = -40$, $k_x = -5$, $\tau_x = 300$, $VT_d = -35$ and $k_d = -6.24$ (units of $\mu$F/cm², mV, mS/cm² and ms).
Table 1 prints the unit of $k_d$ as "-mV" rather than "mV"; this page records the value $-6.24$ as printed and
does not resolve the extra sign in the unit.

The default values satisfy these restrictions, and the default value of $G_{Ca}$ is positive.


For the default parameters the source finds
that $C_0$ consists of two attracting sheets and one repelling sheet separated by two fold curves (its Eq. (6)).

The source states that its flow is equivalent to the slow flow on the attracting
sheets and reversed on the repelling sheet.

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
  <https://doi.org/10.1371/journal.pone.0209498>; published version: Eq. (1) on p. 3, the
  steady-state functions and Table 1 on p. 4, Eqs. (3)–(7) on p. 5, Eqs. (8)–(10) on p. 7, Eq. (11) on p. 8; the folded
  node at the default parameters (Table 2) and the global return mechanism on p. 10; the twisted slow manifold
  (Fig. 3) on pp. 10–11; and the boundaries of the region with early afterdepolarizations, obtained by continuation,
  on pp. 12–15.
