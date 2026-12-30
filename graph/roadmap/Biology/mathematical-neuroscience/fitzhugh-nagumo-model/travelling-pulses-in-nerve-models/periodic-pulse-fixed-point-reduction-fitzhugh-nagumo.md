# Fixed-point reduction for periodic FitzHugh-Nagumo travelling pulses

Let $f(r) = r(r - a)(1 - r)$ with $0 < a < \tfrac12$, $\epsilon, \gamma, \ell > 0$, $c > 0$, and $\eta = \ell/(2\pi)$. For $\ell$-periodic profiles $\phi_1(y) = \varphi(y/\eta)$ and $\phi_2(y) = \psi(y/\eta)$, the travelling-wave equations become the $2\pi$-periodic system

$$\eta^{-2}\varphi'' + c\eta^{-1}\varphi' = \psi - f(\varphi), \qquad c\eta^{-1}\psi' = \epsilon(\gamma\psi - \varphi).$$

Write $\langle h \rangle = (2\pi)^{-1}\int_0^{2\pi} h(x)\,dx$, $\mathrm{I}_0 h = h - \langle h \rangle$, $D = d/dx$, and let $D^{-1}h$ be the unique zero-average $2\pi$-periodic antiderivative of a zero-average continuous function $h$. For $\rho > 0$, let $\mathcal{S}_\rho = \{x \in \mathbb{C} : |\operatorname{Im} x| < \rho\}$, and let $\mathcal{F}$ be the [complete](../../../../Topology/uniform-spaces/complete-space.md) [normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md) of $2\pi$-periodic [real-analytic](../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md) functions $h(x) = \sum_{k=0}^\infty h_k \cos(kx) + \sum_{k=1}^\infty h_{-k} \sin(kx)$ extending continuously to $\overline{\mathcal{S}_\rho}$ with finite [norm](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md) $\lVert h \rVert = \sum_{k=-\infty}^\infty |h_k| \cosh(\rho k)$, setting $\mathcal{F}_0 = \mathrm{I}_0\mathcal{F}$.

If $(\varphi, \psi)$ is a $2\pi$-periodic solution with speed $c > 0$ whose mean $\langle \varphi \rangle$ is uniquely determined by $\varphi_0 = \mathrm{I}_0 \varphi$ via the zero-average condition $\langle \gamma f(\varphi) - \varphi \rangle = 0$, then setting $\kappa = \eta(c - c^{-1}\epsilon\gamma)$ and $N_c(\varphi_0) = -f(\varphi) + \epsilon\gamma\varphi_0 + \epsilon c^{-1}\eta D^{-1}[\gamma f(\varphi) - \varphi]$, the system reduces to the fixed-point equation

$$\varphi_0 = \mathcal{N}_c(\varphi_0), \qquad \mathcal{N}_c(\varphi_0) = \eta^2 (D^2 - \kappa^2 \mathrm{I})^{-1}(\mathrm{I} - \kappa D^{-1})\mathrm{I}_0 N_c(\varphi_0),$$

with $\psi$ recovered from $\langle \psi \rangle = \langle f(\varphi) \rangle$ and $c(\psi - \langle \psi \rangle) = \epsilon\gamma[\eta^{-1}\varphi' + c\varphi_0] + \epsilon\eta D^{-1}[\gamma f(\varphi) - \varphi]$.

## Depends on

- [Derivative of a function of one real variable at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Mean over one period](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/period-mean.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Derivative of an interval integral with respect to its upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Fourier coefficient identity for a periodic function and its derivative at nonzero frequencies](../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-on-eq-of-has-deriv-at.md)
- [Uniqueness of a continuous periodic function from its Fourier coefficients on one period](../../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-on-eq-zero.md)

## Expansion

- Existence and uniqueness of a zero-average $2\pi$-periodic antiderivative $D^{-1}h$ for each continuous $2\pi$-periodic $h$ of mean zero, with $D^{-1}h \in \mathcal{F}_0$ whenever $h \in \mathcal{F}_0$.
- Closure of $\mathcal{F}$ under pointwise multiplication.
- Prove that $D^2 + \kappa D$ is invertible on $\mathcal{F}_0$ and satisfies $(D^2 + \kappa D)^{-1} = (D^2 - \kappa^2 \mathrm{I})^{-1}(\mathrm{I} - \kappa D^{-1})$ (Arioli and Koch 2015, Section 2.1, Equations (2.6)–(2.7)).
  The required bijections for both second-order operators are from $\{u \in \mathcal{F}_0 : Du, D^2u \in \mathcal{F}_0\}$ onto $\mathcal{F}_0$, including when $\kappa = 0$.

## Sources

- G. Arioli and H. Koch, *Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation*, Nonlinear Anal. 113 (2015), 51–70, Section 2.1, Eqs. (2.1)–(2.9), <https://doi.org/10.1016/j.na.2014.09.023>.
