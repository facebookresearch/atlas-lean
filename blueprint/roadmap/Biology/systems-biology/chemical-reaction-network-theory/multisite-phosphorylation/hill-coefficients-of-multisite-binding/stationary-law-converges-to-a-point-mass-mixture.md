# Stationary law converges to a point-mass mixture

In a multisite system whose number of bound sites is a density-dependent birth–death process, what is the large-$N$ limit of the stationary law of the fraction of bound sites at a concentration where the entropy function has several global minimizers? This page describes that limit law.

**Setting.** A macromolecule has $N$ binding (or phosphorylation) sites, and $v > 0$ is the ligand concentration. Let the number $Y_N$ of bound sites be a density-dependent birth–death process on $\{0,\dots,N\}$ that jumps from $k$ to $k+1$ at rate $Nb^{(N)}(k/N)$ and from $k$ to $k-1$ at rate $Nd^{(N)}(k/N)$, where $b^{(N)}$ and $d^{(N)}$ are Lipschitz continuous on $[0,1]$, positive on $(0,1)$, with $b^{(N)}(1)=d^{(N)}(0)=0$, $b^{(N)}$ linear in $v$, $b^{(N)} - d^{(N)} \to F$ and $\ln(d^{(N)}/b^{(N)}) \to \ln r$ as $N\to\infty$. Then $X_N = Y_N/N$ follows $\dot x = F(x)$ in the limit. Its stationary law $\bar\pi_N$ is a probability measure on $\{0, 1/N, \dots, 1\}$, and it satisfies a large deviation principle with rate given by the entropy function $I(x) = \int_0^x \ln r(u)\,du - \min_{[0,1]}\int_0^{\cdot}\ln r$. Write $b = \lim_N b^{(N)}$ and $d = \lim_N d^{(N)}$ for the limiting birth and death rates. Assume:

- (4.1) $\dot x = F(x)$ has finitely many equilibria $x_1,\dots,x_m$, and $I(x_i)=0$, $I'(x_i)=0$ and $I''>0$ in a neighbourhood of each $x_i$;
- (4.2) $\int_0^1|\ln r(u)|\,du < \infty$;
- (4.3) $b(x)/(1-x)\to\ell_{b,0}$ and $d(x)/x\to\ell_{d,0}$ as $x\to0^+$, and $b(x)/(1-x)\to\ell_{b,1}$ and $d(x)/x\to\ell_{d,1}$ as $x\to1^-$, with four positive constants $\ell_{b,0},\ell_{b,1},\ell_{d,0},\ell_{d,1}$;
- (4.4) $r$ is left-continuous on $(0,1)$ and piecewise $C^2$: $r$, $r'$ and $r''$ have finitely many discontinuities in $(0,1)$;
- (4.5) $M = \limsup_{N\to\infty} \max_{1\le j\le N}\bigl|\sum_{k=1}^{j}\ln\frac{d^{(N)}(k/N)}{b^{(N)}(k/N)} - \sum_{k=1}^{j}\ln r(k/N)\bigr|$ is finite.

For a point $x$, $\delta_x$ is the point mass at $x$. A mixture $\sum_i c_i\delta_{x_i}$ has non-negative weights $c_i$ that sum to one.

**Theorem.** Under assumptions (4.1)–(4.5), if at some critical concentration $v_c$ the function $I$ attains its minimum at two distinct points $x_1 \ne x_2$, then $\bar\pi_N$ converges weakly to a mixture $\sum_i c_i\delta_{x_i}$ of point masses at the minimizers.

## Expansion

In the birth–death picture the stationary law concentrates where $I$ vanishes. At a concentration where two stable equilibria have equal "free energy", the stationary law splits its mass between them.

## Sources

- Michaël Dougoud, Christian Mazza and Laura Vinckenbosch, "Ultrasensitivity and sharp threshold theorems for multisite systems", arXiv:1511.03150 (2015), Corollary 12, <https://doi.org/10.48550/arXiv.1511.03150>. Published version: Journal of Physics A: Mathematical and Theoretical 50 (2017) 075601, <https://doi.org/10.1088/1751-8121/aa54e3>.
