# Gorham-Mackey theorem: kernel Stein discrepancies detect convergence and non-convergence

For distantly dissipative targets, kernel Stein discrepancies with inverse multiquadric kernels detect both convergence and non-convergence of sequences of measures to the target, while Gaussian kernels can miss non-convergence in dimension three and higher.

**Theorem (Gorham–Mackey).** Let $P$ have a positive differentiable density $p$ on $\mathbb{R}^d$ with score $b=\nabla\log p$, and for a kernel $k\in C^{(1,1)}_b$ let $S(\mu,\mathcal{T}_P,\mathcal{G}_k)$ be the kernel Stein discrepancy of a probability measure $\mu$, with the Langevin Stein operator $\mathcal{T}_Pg=\langle b,g\rangle+\nabla\cdot g$ over the unit ball $\mathcal{G}_k$ of the vector-valued RKHS. Call $P$ distantly dissipative if $\liminf_{r\to\infty}\kappa(r)>0$ with $\kappa(r)=\inf\{-2\langle b(x)-b(y),x-y\rangle/\|x-y\|_2^2:\|x-y\|_2=r\}$, and let $\mathcal{P}$ be the class of distantly dissipative $P$ with Lipschitz score.

1. (Detection) If $P\in\mathcal{P}$ and $k(x,y)=(c^2+\|x-y\|_2^2)^\beta$ with $c>0$ and $\beta\in(-1,0)$, then $S(\mu_m,\mathcal{T}_P,\mathcal{G}_k)\to0$ implies $\mu_m\Rightarrow P$.
2. (Failure for light-tailed kernels) If $d\ge3$, $P=N(0,I_d)$, and $\gamma(r)=\sup\{\max(|k(x,y)|,\|\nabla_xk(x,y)\|_2,|\langle\nabla_x,\nabla_y\rangle k(x,y)|):\|x-y\|_2\ge r\}$ satisfies $\gamma(r)=o(r^{-\alpha})$ with $\alpha=(\tfrac12-\tfrac1d)^{-1}$, then there are $\mu_m$ with $S(\mu_m,\mathcal{T}_P,\mathcal{G}_k)\to0$ but $\mu_m\not\Rightarrow P$.
3. (Convergence implies small discrepancy) If $k\in C^{(2,2)}_b$, $b$ is Lipschitz and $E_P\|b(Z)\|_2^2<\infty$, then $S(\mu_m,\mathcal{T}_P,\mathcal{G}_k)\to0$ whenever $d_{W_{\|\cdot\|_2}}(\mu_m,P)\to0$, the Wasserstein-1 distance with Euclidean ground norm.

Part 2 shows that Gaussian, Matérn and compactly supported kernels can fail to detect non-convergence in dimension $d\ge3$; part 1 relies on the slow decay of the inverse multiquadric kernel, which makes the Stein set contain coercive functions and forces tightness.

## Expansion

For part 1, lower-bound the kernel Stein discrepancy by a bounded-Lipschitz distance to $P$: show uniform tightness of $\mu_m$ using coercive functions in $\mathcal{T}_P\mathcal{G}_k$ available for the inverse multiquadric kernel with $\beta>-1$, and on tight families approximate bounded Lipschitz test functions by Stein-equation solutions whose derivatives are controlled under distant dissipativity. For part 2, construct sequences of increasingly diffuse measures in $d\ge3$ whose discrepancy vanishes because the kernel decays faster than the relevant power. For part 3, couple $\mu_m$ with $P$ optimally in $W_1$ and bound $|E_{\mu_m}\mathcal{T}_Pg-E_P\mathcal{T}_Pg|$ for $g\in\mathcal{G}_k$ by the Lipschitz constants of $b$ and of $g,\nabla g$ (from $k\in C^{(2,2)}_b$), together with the second moment of $b$ under $P$ through the Cauchy–Schwarz inequality, as in the source's coupling estimate.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Gorham and L. Mackey, *Measuring sample quality with kernels*, Proceedings of the 34th International Conference on Machine Learning, PMLR 70 (2017), 1292–1301, Sections 3–4, [https://proceedings.mlr.press/v70/gorham17a.html](https://proceedings.mlr.press/v70/gorham17a.html).
