# The hidden-skill insurance economy with public and private contracts

A continuum of individuals of measure one differ in a skill $n > 0$ with density $f(n)$
on $(0, \infty)$. An individual of skill $n$ produces output $z$ by working
$z/n$ hours, learns $n$ privately before choosing $z$, chooses $z$ to maximize its utility given the contract, and has utility $U(c, z; n) = u\big(c - h(z/n)\big)$, with $u$ increasing and concave and $h$
increasing and convex. Under a *linear contract* with rate $m$, income is taxed at rate $m$ and the revenue is rebated as a lump sum, so that
consumption is $c = (1 - m)z + r$; with average earnings $\bar z = \int z f(n)\,dn$ and rebate $r = m\bar z$, a single insurer choosing $m$
behind the veil of ignorance maximizes $W = \int u\big(z(1 - m) + m\bar z - h(z/n)\big) f(n)\,dn$. Rates satisfy $m < 1$ and average earnings $\bar z > 0$ are taken to be
differentiable in $1 - m$, and the elasticity $\varepsilon_{\bar z, 1 - m}$ is that of $\bar z$ with respect to $1 - m$, and $\overline{u'} = \int u' f(n)\,dn$ is average marginal utility.

With both insurers, a private contract with rate $t$ applies to output, giving net-of-private-insurance income $w = (1 - t)z + t\bar z$; the
government observes only $w$ and taxes it at rate $\tau$, giving disposable income $c = (1 - \tau)w + \tau\bar w$, where $\bar w$ is
average $w$. The *total tax rate* $m$ is
defined by $1 - m = (1 - t)(1 - \tau)$. The private insurer's rate is a given differentiable function $\tau \mapsto t(\tau) < 1$, not
assumed to maximize expected utility; the *crowd-out rate* is $\rho = -\,d\log(1 - t)/d\log(1 - \tau)$ (the source writes $r$), and, with $\tau < 1$ and $\bar w > 0$ differentiable in
$1 - \tau$, $\varepsilon_{\bar w, 1 - \tau}$ is the elasticity of $\bar w$ with respect to $1 - \tau$, taking the private response $t(\tau)$ into account. The government chooses $\tau$ to maximize
expected utility $W$.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Raj Chetty and Emmanuel Saez, "Optimal Taxation and Social Insurance with Endogenous Private Insurance", *American Economic Journal: Economic Policy* 2(2) (2010), 85–114, <https://doi.org/10.1257/pol.2.2.85>, Section II.A (the hidden-skill model, (1) and the utility (2)), Section II.B (the single-insurer program (3)) and Section II.C (the
  layered private and public contracts, the total tax rate, the crowd-out rate and the elasticity before Proposition 1). The differentiability and positivity of $\bar z$, $\bar w$, $1 - m$, $1 - \tau$ and $1 - t$ are added so
  that the elasticities and the crowd-out rate are defined.
