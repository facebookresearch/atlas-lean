# Infinite class system of the quasispecies model and convergence of equilibria

**Finite model.** Genotypes are sequences of length $\ell\ge1$ over an alphabet of $\kappa\ge2$ letters; class $k\in\{0,\dots,\ell\}$ collects genotypes at Hamming distance $k$ from a master sequence, with class-dependent fitness $f(k)>0$. Each site mutates independently with probability $q\in(0,1)$ per replication, so a class-$i$ parent produces a class-$k$ offspring with probability $M(i,k)=\mathbb P\big(i-\mathrm{Bin}(i,\tfrac q{\kappa-1})+\mathrm{Bin}(\ell-i,q)=k\big)$. Eigen's system for class frequencies $x_k$ is

$$x_k'=\sum_{i=0}^{\ell}x_if(i)M(i,k)-x_k\sum_{i=0}^{\ell}x_if(i),$$

which, for $q\in(0,1)$, has a unique stationary point $x^\ast$ in the simplex (the normalized left Perron eigenvector of the strictly positive matrix $W=\mathrm{diag}(f)M$, with mean fitness its Perron eigenvalue), attracting every trajectory started in the simplex. Both properties need $q>0$: at $q=0$, $M$ is the identity and every vertex of the simplex is stationary.

**Infinite system.** In the regime $\ell\to\infty$, $q\to0$, $\ell q\to a\in(0,\infty)$, back mutations vanish and forward mutations become Poisson($a$). Let $f_\infty:\mathbb N\to(0,\infty)$ extend $f$, with a strict maximum at $0$ and $f_\infty(k)\to1$. The limit system is

$$y_k'=\sum_{i=0}^{k}y_if_\infty(i)\,e^{-a}\frac{a^{k-i}}{(k-i)!}-y_k\sum_{i\ge0}y_if_\infty(i),\qquad k\ge0 .$$

Solutions are taken with initial data in $E=\{y\in\ell^1:\ y_k\ge0\ \text{for all }k,\ \sum_ky_k=1\}$, which is positively invariant; all statements below about the infinite system concern such solutions. Let $I(f_\infty)$ be the set of $i$ with $f_\infty(i)e^{-a}>1$ and $f_\infty(i)>f_\infty(j)$ for all $j>i$, listed $i_1<\dots<i_N$. For each $i\in I(f_\infty)$ there is exactly one stationary probability vector $\rho^i$ with $\rho^i_0=\dots=\rho^i_{i-1}=0<\rho^i_i$.

**Theorem (basins in the infinite system).** A solution satisfies $y_k(t)\to\rho^{i_h}_k$ for all $k$ iff $y_0(0)=\dots=y_{i_{h-1}}(0)=0$ and $\max_{i_{h-1}<i\le i_h}y_i(0)>0$, with the convention $i_0=-1$ (so for $h=1$ the vanishing condition is empty); then $y(t)\to\rho^{i_h}$ in $\ell^1$.

**Theorem (convergence of trajectories).** Let $x$ solve the finite system with $x(0)$ in the simplex and $y$ solve the infinite system with $y(0)\in E$. If $x_k(0)\to y_k(0)$ for every $k$ in the regime above, then $\sup_{0\le t\le T}|x_k(t)-y_k(t)|\to0$ for every $k$ and $T>0$.

**Theorem (error threshold for equilibria).** In the same regime, the finite stationary point satisfies

$$x^\ast_k\to\begin{cases}0 & \text{if } f(0)e^{-a}<1,\\ \rho^0_k & \text{if } f(0)e^{-a}>1,\end{cases}\qquad k\ge0,$$

with $\rho^0$ the stationary solution of the infinite system with $\rho^0_0>0$. The same results hold for the discrete-time (deterministic Moran) version.

## Expansion

In the limit a class can only feed higher classes, but the system is not lower triangular as it stands: $y_0'=y_0\big(f_\infty(0)e^{-a}-\sum_{i\ge0}y_if_\infty(i)\big)$ involves the mean fitness of all classes, so $y_0$ solves no closed equation. When $y_0(0)>0$, the ratios $z_k=y_k/y_0$ satisfy the linear, lower triangular system $z_k'=\sum_{i=0}^{k}z_if_\infty(i)e^{-a}\frac{a^{k-i}}{(k-i)!}-z_kf_\infty(0)e^{-a}$ with $z_0\equiv1$, so each $z_k$ solves a linear ODE driven by lower classes, and $y_0=\big(\sum_kz_k\big)^{-1}$. A class $i$ can sustain itself only if its replication rate without mutation, $f_\infty(i)e^{-a}$, is at least the asymptotic mean fitness; the stationary solutions above, one for each element of $I(f_\infty)$, are those where it is larger, and the lowest occupied record class determines the limit. The threshold $f(0)e^{-a}=1$ is Eigen's error threshold in the long-genome limit: $e^{-a}$ is the probability of an error-free copy when the mean number of mutations per genome is $a$. Comparison lemmas for linear ODEs give the termwise convergence of trajectories and equilibria.

Derived here, not stated in the source: a stationary probability vector $\rho$ with leading index $i$ has mean fitness $f_\infty(i)e^{-a}$, by the equation for $k=i$; when $f_\infty(i)>f_\infty(k)$ for all $k>i$, the equations for $k>i$ then fix $\rho_{i+1},\rho_{i+2},\dots$ in turn from $\rho_i$, so $\rho$ is unique up to scale, hence unique. Such a vector can exist although $I(f_\infty)$ is empty: let $a=1$, $f_\infty(0)=e$ and $f_\infty(k)=k/(k+3)$ for $k\ge1$. These fitnesses satisfy the assumptions above, and $I(f_\infty)$ is empty. Define $u_0=1$ and $u_k\big(e-f_\infty(k)\big)=\sum_{j<k}u_jf_\infty(j)/(k-j)!$ for $k\ge1$, the stationary equations with mean fitness $f_\infty(0)e^{-a}=1$ and leading index $0$; every $u_k$ is positive. For $k\ge3$ the recursion gives $u_k<\max_{j<k}u_j$, so $u$ is bounded, and the series $U(z)=\sum_ku_kz^k$ and $W(z)=\sum_kf_\infty(k)u_kz^k$ converge on $[0,1)$. There $U=e^{z-1}W$, and $(k+3)f_\infty(k)u_k=ku_k$ for $k\ge1$ gives $z\big(1-e^{z-1}\big)W'=3e-\big(3-ze^{z-1}\big)W$ on $(0,1)$. As $W'\ge0$ there, $\big(3-ze^{z-1}\big)W\le3e$, so $U\le W\le3e/2$ and $\sum_ku_k\le3e/2$. Summing the stationary equations over $k$ shows that $\rho=u/\sum_ku_k$ has mean fitness $1$, so $\rho$ is a stationary probability vector with $\rho_0>0$. The constant solution $y(t)=\rho$ starts in $E$ and does not tend to $0$, although $I(f_\infty)$ is empty, and the system has a stationary probability vector while $I(f_\infty)$ has no element. This example has $f_\infty(0)e^{-a}=1$; a hypothesis that $f_\infty(i)e^{-a}\neq1$ for every $i$ with $f_\infty(j)<f_\infty(i)$ for all $j>i$ would exclude it. It also has $f(0)e^{-a}=1$, the case the error-threshold theorem leaves out: there the limit system has the nonzero stationary solution $\rho$.

## Remarks

Dalmau's Theorem 3.1 adds a last clause, "Otherwise, $y_k(t)$ converges to 0 for all $k \ge 0$"; this fails, see the Expansion. His proof of it (Section 4) treats only the case "if $i_1 = 0$ and $y_0(0) > 0$". His Proposition 2.2 states that "The system (Eig∞) has as many stationary solutions as there are elements in $I(f_\infty)$"; this fails too, see the Expansion. His Theorem 3.3 states the first case for "$f(0)e^{-a} \le 1$"; his proof of it (Section 6) uses that the limit system "only admits the solution $y_k^* = 0$ when $f(0)e^{-a} < 1$". He takes "a finite alphabet of cardinality $\kappa$", where a mutation picks "one of the $\kappa - 1$ remaining letters", and leaves $\kappa \ge 2$ implicit.

## Sources

- Joseba Dalmau, "Asymptotic behavior of Eigen's quasispecies model", Bulletin of Mathematical Biology 80 (2018), no. 7, 1689–1712, <https://doi.org/10.1007/s11538-018-0420-8>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1704.07280v1.
- Joseba Dalmau, "Asymptotic behavior of Eigen's quasispecies model", arXiv:1704.07280v1 (2017): Section 2 (models; Assumption (B); Propositions 2.1–2.2 on stationary solutions), Theorem 3.1 (basins of the infinite system) and its proof in Section 4, Theorem 3.2 (convergence of trajectories), Theorem 3.3 (convergence of equilibria and error threshold) and its proof in Section 6, Appendix Lemmas A.1–A.3, <https://arxiv.org/abs/1704.07280v1>.
