# Ruelle's superstability and Kirkwood–Salsburg uniqueness theorem for continuum fluids

For superstable, lower-regular pair potentials every tempered Gibbs state has correlation functions bounded by $\xi^n$ and Gaussian occupation tails; at small activity the Kirkwood–Salsburg equation is a contraction, so the infinite-volume state is unique.

Let $d\ge1$, $\beta>0$, and let $\Phi:\mathbb{R}^d\to\mathbb{R}\cup\{+\infty\}$ be measurable and even. For a finite configuration $X=(x_1,\dots,x_n)$ put $U(X)=\sum_{i<j}\Phi(x_i-x_j)$ and, for disjoint $X,Y$, $W(X;Y)=\sum_{x\in X,y\in Y}\Phi(x-y)$. Partition $\mathbb{R}^d$ into the unit cubes $\Delta_r=r+[0,1)^d$, $r\in\mathbb{Z}^d$, and let $n_r(X)$ be the number of points of $X$ in $\Delta_r$.

- *Stability:* $U(X)\ge-Bn$ for all $X$ with $n$ points, for some $B\ge0$.
- *Superstability:* there are $A>0$, $B\ge0$ with $U(X)\ge\sum_r\bigl(An_r(X)^2-Bn_r(X)\bigr)$ for all finite $X$ (this implies stability with the same $B$).
- *Lower regularity:* there is a decreasing $\Psi:[0,\infty)\to[0,\infty)$ with $\sum_{r\in\mathbb{Z}^d}\Psi(|r|)<\infty$ and $W(X;Y)\ge-\sum_{r,s}\Psi(|r-s|)\,n_r(X)\,n_s(Y)$ for all finite disjoint $X,Y$.
- *Regularity:* $C(\beta)=\int_{\mathbb{R}^d}|e^{-\beta\Phi(x)}-1|\,dx<\infty$.

For an activity $z$, the Kirkwood–Salsburg equations for symmetric correlation functions $\rho=(\rho_n)_{n\ge1}$, with $\rho_0:=1$, read

$$\rho_n(x_1,\dots,x_n)=z\,e^{-\beta W(x_1;x_2,\dots,x_n)}\sum_{m\ge0}\frac1{m!}\int_{(\mathbb{R}^d)^m}\prod_{j=1}^m\bigl(e^{-\beta\Phi(x_1-y_j)}-1\bigr)\rho_{n-1+m}(x_2,\dots,x_n,y_1,\dots,y_m)\,dy,$$

where, by symmetry, $x_1$ may be replaced by any chosen point; one chooses (measurably) a point $x_i$ with $W(x_i;X\setminus x_i)\ge-2B$, which exists by stability. Let $E_\xi$ be the Banach space of such sequences with norm $\sup_n\xi^{-n}\operatorname{ess\,sup}|\rho_n|$.

*Theorem.* (a) If $\Phi$ is stable and regular, put $\xi=C(\beta)^{-1}$ and $z_0=(e^{2\beta B+1}C(\beta))^{-1}$. For complex $|z|<z_0$ the linear part of the Kirkwood–Salsburg map has norm less than one on $E_\xi$, the equations have a unique solution $\rho^{(z)}\in E_\xi$, it is analytic in $z$ on that disc, and for $0<z<z_0$ the grand-canonical correlation functions of cubes $\Lambda\uparrow\mathbb{R}^d$ converge pointwise to $\rho^{(z)}$.

(b) If $\Phi$ is superstable, lower regular and regular, then for each $z>0$ there are $\xi_1>0$ and $\gamma>0$, $\delta\in\mathbb{R}$ such that the correlation functions of every tempered Gibbs measure $\mu$ (infinite-volume DLR state supported on configurations with $\sum_{|r|\le L}n_r^2=O(L^d)$) satisfy $\rho_n\le\xi_1^n$, and $\mu\{n_r\ge k\}\le e^{-\gamma k^2+\delta k}$ for all $r\in\mathbb{Z}^d$, $k\ge0$.

(c) Under the hypotheses of (b) there is $z_1\in(0,z_0]$ such that for $0<z<z_1$ there is exactly one tempered Gibbs measure, and its correlation functions are $\rho^{(z)}$.

## Context

Graduate and research mathematical physics. Superstability covers Lennard-Jones type potentials and is the standard framework for infinite-volume continuum states; the Kirkwood–Salsburg contraction gives the classical Ruelle–Penrose bound on the radius of analyticity in the activity.

## Depends on

- [Ruelle stability, superstability, and temperedness of pair potentials](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-stability-and-temperedness.md)

## Proof depends on

- [Ruelle stability, superstability, and temperedness of pair potentials](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-stability-and-temperedness.md)
- [Convergence of the Mayer cluster expansion for continuum gases](../../../StatisticalMechanics/continuous-spin-and-continuum-models/mayer-cluster-and-widom-rowlinson/mayer-cluster-expansion-and-convergence.md)

## Expansion

(a) With the chosen point, $e^{-\beta W}\le e^{2\beta B}$, and the $m$-sum is bounded by $\sum_mC(\beta)^m\xi^{n-1+m}/m!$, so the linear part has norm at most $\xi^{-1}e^{2\beta B}e^{\xi C(\beta)}$, minimized at $\xi=C(\beta)^{-1}$ with value $e^{2\beta B+1}C(\beta)$; the Neumann series gives existence, uniqueness and analyticity, and dominated convergence applied term by term to the finite-volume series gives the pointwise limit. (b) Ruelle's superstability estimates bound conditional occupation probabilities of cubes by Gaussian tails, uniformly in boundary conditions in the tempered class, using lower regularity to control the interaction with distant particles. (c) Every DLR measure has correlation functions solving the Kirkwood–Salsburg equations; the bound $\xi_1$ from (b) lies below the upper end of the contraction interval for small $z$, giving uniqueness. Missing prerequisites: point processes on $\mathbb{R}^d$ and DLR Gibbs measures, correlation functions of point processes, and the Banach spaces $E_\xi$.

## Sources

- D. Ruelle, *Superstable interactions in classical statistical mechanics*, Communications in Mathematical Physics 18 (1970), no. 2, 127–159, doi:10.1007/bf01646091.
- D. Ruelle, *Statistical Mechanics*, World Scientific, 1999, doi:10.1142/4090 (Kirkwood–Salsburg equations and the activity expansion).
