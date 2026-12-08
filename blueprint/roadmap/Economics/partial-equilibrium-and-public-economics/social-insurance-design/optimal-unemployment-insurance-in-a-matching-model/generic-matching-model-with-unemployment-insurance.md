# The generic matching model with unemployment insurance

A measure one of identical workers and a measure one of identical firms meet through a matching function $m(e, v)$ with
constant returns to scale, differentiable and increasing in aggregate search effort $e$ and vacancies $v$, with $m \le 1$.
Tightness is $\theta = v/e$; a jobseeker finds a job at rate $f(\theta) = m(1, \theta)$ per unit of effort and a vacancy is filled
with probability $q(\theta) = f(\theta)/\theta$; $1 - \eta = \theta f'(\theta)/f(\theta)$. Posting a vacancy takes $\rho \in (0, 1)$
recruiters, so with $l$ employees there are $n = l/(1 + \tau(\theta))$ producers, where $\tau(\theta) = \rho/(q(\theta) - \rho)$ and
$q(\theta) > \rho$. The firm has a differentiable, increasing, concave production function $y(n)$; its labor demand
$l^d(\theta, w)$ solves $y'(l^d/(1 + \tau(\theta))) = (1 + \tau(\theta))\,w$.

Workers have a differentiable, increasing, concave utility $U(c)$ of consumption and a differentiable, increasing, convex
disutility $\psi(e)$ of search effort. The government gives consumption $c^e$ to employed and $c^u < c^e$ to unemployed workers,
subject to $y(n) = (1 - l)\,c^u + l\,c^e$; the utility gain from work is $\Delta U = U(c^e) - U(c^u)$ and the replacement rate is
$R = 1 - (c^e - c^u)/w$. Effort supply $e^s(f(\theta), \Delta U)$ solves $\psi'(e) = f(\theta)\,\Delta U$, and labor supply is
$l^s(\theta, \Delta U) = e^s(f(\theta), \Delta U)\,f(\theta)$. Given a wage mechanism $w(\theta, \Delta U)$, the equilibrium tightness
$\theta(\Delta U)$ solves $l^s(\theta, \Delta U) = l^d(\theta, w(\theta, \Delta U))$.

Social welfare in the feasible allocation indexed by $(\theta, \Delta U)$ is

$$SW(\theta, \Delta U) = l^s(\theta, \Delta U)\,\Delta U + U(c^u(\theta, \Delta U)) - \psi(e^s(f(\theta), \Delta U)),$$

where $c^u(\theta, \Delta U)$ solves

$$y\big(l^s/(1 + \tau(\theta))\big) = l^s\, U^{-1}(U(c^u) + \Delta U) + (1 - l^s)\,c^u,$$

and $w = y'(n)/(1 + \tau(\theta))$ is the
notional wage. At an allocation with $e > 0$, $\theta > 0$ and $0 < l < 1$, the statistics are the microelasticity

$$\varepsilon^m = (\Delta U/(1 - l))\,\partial l^s/\partial \Delta U|_\theta,$$

the
discouraged-worker elasticity $\varepsilon^f = (f(\theta)/e)\,\partial e^s/\partial f|_{\Delta U}$, the macroelasticity
$\varepsilon^M = (\Delta U/(1 - l))\,dl/d\Delta U$ along the equilibrium, and the harmonic mean $\phi$ of marginal utilities,
$1/\phi = l/U'(c^e) + (1 - l)/U'(c^u)$.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section I (labor market, firms, the UI program, workers, wage mechanism) and Section II.A–B (feasible allocation,
  equilibrium (5), Definitions 1–3, equation (12)) and Definition 5. The conditions $e > 0$, $\theta > 0$ and $0 < l < 1$ are added so that the statistics are defined.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section, definition, proposition and equation locators above were read there.
