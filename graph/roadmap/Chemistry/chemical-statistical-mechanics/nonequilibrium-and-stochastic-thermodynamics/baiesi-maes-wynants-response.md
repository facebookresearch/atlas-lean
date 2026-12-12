# Baiesi-Maes-Wynants Nonequilibrium Response Formula

For a Markov jump process in a nonequilibrium steady state perturbed by a small potential, the linear response of an observable is the sum of an entropic term, half the equilibrium fluctuation-dissipation term, and a frenetic term correlating the observable with the change in escape activity.

Let $X$ be finite, $\beta>0$, and $w(y\to x)\ge0$, $x\ne y$, time-independent rates of an irreducible chain with stationary distribution $\pi$ (detailed balance is not assumed). Let $V,O:X\to\mathbb{R}$ and let $h:\mathbb{R}\to\mathbb{R}$ be bounded, measurable and supported in $[t_{0},\infty)$. The perturbed rates are

$$
w_{h}(y\to x)=w(y\to x)\exp\Big(\frac{\beta h(t)}{2}\big(V(x)-V(y)\big)\Big),
$$

and the process starts from $\pi$ at time $t_{0}$. Let $L$ be the unperturbed generator, $(Lf)(y)=\sum_{x\ne y}w(y\to x)(f(x)-f(y))$, and write $\langle\cdot\rangle$ for the unperturbed stationary process. Define the response function by $\langle O(x_{t})\rangle_{h}-\langle O\rangle=\int_{t_{0}}^{t}R(t,s)h(s)\,ds+o(\|h\|_{\infty})$. Then for $t_{0}<s<t$

$$
R(t,s)=\frac{\beta}{2}\,\frac{\partial}{\partial s}\big\langle V(x_{s})O(x_{t})\big\rangle-\frac{\beta}{2}\big\langle(LV)(x_{s})\,O(x_{t})\big\rangle ,
$$

where the first term is entropic and the second frenetic; $\frac{\beta}{2}(LV)(y)$ is the first-order change of the escape rate from $y$. If $\pi$ satisfies detailed balance, the two terms are equal and $R(t,s)=\beta\,\partial_{s}\langle V(x_{s})O(x_{t})\rangle$, the equilibrium fluctuation-dissipation theorem.

## Context

The formula extends the fluctuation-dissipation theorem to driven steady states, identifies dynamical activity (frenesy) as the new ingredient of nonequilibrium response, and is used to analyze response in active and driven chemical systems.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiate the Radon-Nikodym density of the perturbed path measure with respect to the unperturbed one at $h=0$: the jump part contributes $\frac{\beta}{2}\int h\,dV(x_{s})$ and the escape-rate part contributes $-\frac{\beta}{2}\int h(s)(LV)(x_{s})\,ds$. Taking the correlation with $O(x_{t})$ and using that $\langle dV(x_{s})\,O(x_{t})\rangle$ for $s<t$ equals $\partial_{s}\langle V(x_{s})O(x_{t})\rangle\,ds$ gives the formula. Under detailed balance, self-adjointness of $L$ in $\ell^{2}(\pi)$ yields $\langle(LV)(x_{s})O(x_{t})\rangle=-\partial_{s}\langle V(x_{s})O(x_{t})\rangle$. Key sub-lemmas: the Girsanov formula for jump processes, differentiability of expectations in $h$ under the dominated convergence theorem, and the martingale property of the compensated jump measure.

## Sources

- [M. Baiesi, C. Maes and B. Wynants, Fluctuations and response of nonequilibrium states, Phys. Rev. Lett. 103 (2009) 010602](https://doi.org/10.1103/PhysRevLett.103.010602)
