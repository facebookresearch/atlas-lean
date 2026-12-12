# Shiraishi-Funo-Saito Classical Speed Limit

For a Markov jump process, the squared $\ell^{1}$ distance travelled by the probability distribution in time $\tau$ is at most twice $\tau$ times the total entropy production times the time-averaged dynamical activity, so fast transformations require large dissipation or activity.

Let $X$ be finite, $\tau>0$, and let $w_{t}(y\to x)\ge0$, $x\ne y$, be rates, piecewise continuous in $t\in[0,\tau]$, with $w_{t}(y\to x)>0$ iff $w_{t}(x\to y)>0$. Let $p(t)$ solve the master equation $\dot p_{x}=\sum_{y\ne x}\big(w_{t}(y\to x)p_{y}-w_{t}(x\to y)p_{x}\big)$. Define the entropy production rate (with $k_{B}=1$ and the convention $0\ln(0/0)=0$, the value $+\infty$ being allowed)

$$
\sigma(t)=\frac12\sum_{x\ne y}\big(w_{t}(y\to x)p_{y}-w_{t}(x\to y)p_{x}\big)\ln\frac{w_{t}(y\to x)p_{y}}{w_{t}(x\to y)p_{x}},
$$

the dynamical activity $\mathcal{A}(t)=\sum_{x\ne y}w_{t}(y\to x)p_{y}(t)$, the total entropy production $\Sigma_{\mathrm{tot}}=\int_{0}^{\tau}\sigma(t)\,dt$, the time-averaged activity $\langle\mathcal{A}\rangle_{\tau}=\tau^{-1}\int_{0}^{\tau}\mathcal{A}(t)\,dt$, and $L(p(0),p(\tau))=\sum_{x}|p_{x}(0)-p_{x}(\tau)|$. Then

$$
L(p(0),p(\tau))^{2}\le2\,\tau\,\Sigma_{\mathrm{tot}}\,\langle\mathcal{A}\rangle_{\tau},
$$

so whenever $\Sigma_{\mathrm{tot}}>0$ and $\langle\mathcal{A}\rangle_{\tau}>0$,

$$
\tau\ge\frac{L(p(0),p(\tau))^{2}}{2\,\Sigma_{\mathrm{tot}}\,\langle\mathcal{A}\rangle_{\tau}} .
$$

Here $L$ is the $\ell^{1}$ distance, twice the usual total-variation distance.

## Context

Thermodynamic speed limits bound how fast a stochastic system such as a chemical reaction network or a molecular switch can change its state in terms of the dissipation it incurs, a classical counterpart of quantum speed limits.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the master equation as $\dot p_{x}=\sum_{y\ne x}J_{xy}$ with antisymmetric currents $J_{xy}=a_{xy}-a_{yx}$, $a_{xy}=w_{t}(y\to x)p_{y}$. Then $L\le\int_{0}^{\tau}\sum_{x}|\dot p_{x}|\,dt\le\int_{0}^{\tau}\sum_{x\ne y}|J_{xy}|\,dt$. The elementary inequality $(a-b)^{2}\le\frac12(a-b)(\ln a-\ln b)(a+b)$ for $a,b>0$ and Cauchy-Schwarz give $\sum_{x\ne y}|J_{xy}|\le\sqrt{2\sigma\mathcal{A}}$, and a second Cauchy-Schwarz in time yields $L\le\sqrt{2\Sigma_{\mathrm{tot}}\tau\langle\mathcal{A}\rangle_{\tau}}$. Key sub-lemmas: the logarithmic-mean inequality, absolute continuity of $t\mapsto p(t)$ for piecewise continuous rates, and handling of the boundary cases with zero probabilities.

## Sources

- [N. Shiraishi, K. Funo and K. Saito, Speed limit for classical stochastic processes, Phys. Rev. Lett. 121 (2018) 070601](https://doi.org/10.1103/PhysRevLett.121.070601)
