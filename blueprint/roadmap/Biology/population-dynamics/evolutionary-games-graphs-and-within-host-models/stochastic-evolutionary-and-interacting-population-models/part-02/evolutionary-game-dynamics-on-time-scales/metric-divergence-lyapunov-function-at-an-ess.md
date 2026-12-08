# Metric divergence Lyapunov function at an ESS

This page replaces the geometry behind the Kullback–Leibler divergence by a Riemannian metric on the simplex built from escort functions. It asks which divergence then serves as a local Lyapunov function at an evolutionarily stable state for the continuous-time adaptive dynamics of that metric.

**Setting.** On the simplex $\Delta_n = \{x \in \mathbb R^n : x_i \ge 0,\ \sum_i x_i = 1\}$, let $f : \Delta_n \to \mathbb R^n$ be a fitness landscape, and write $u\cdot w = \sum_i u_iw_i$. An interior state $\hat x$ (every $\hat x_i > 0$) is an **evolutionarily stable state (ESS)** if $\hat x\cdot f(x) > x\cdot f(x)$ for all $x \ne \hat x$ in a neighbourhood of $\hat x$. The Kullback–Leibler (KL) divergence is $D(x) = \sum_i\hat x_i\log(\hat x_i/x_i)$.

An **escort function** is a function $e : (0,1] \to \mathbb R$ that is nondecreasing and strictly positive. Its **escort logarithm** is $\log_e(y) = \int_1^y dv/e(v)$. The metrics considered here are the diagonal Riemannian metrics $G$ on the interior of the simplex whose components have reciprocals that are escort functions: $G_{ij}(x) = \delta_{ij}/e_i(x_i)$ for escort functions $e_1,\dots,e_n$, where $\delta_{ij}$ is the Kronecker delta. The Shahshahani metric is the case $e_i(y) = y$ for every $i$.

With $\mathbf 1$ the vector of ones, $g = G^{-1}\mathbf 1$ and $C = G^{-1} - (\mathbf 1^{\mathsf T}g)^{-1}gg^{\mathsf T}$, the **adaptive dynamics** of $G$ and $f$ on $\mathbb T = \mathbb R$ is $\dot x_i = \sum_j C_{ij}(x)f_j(x)$. For the metrics above it reads

$$\dot x_i = e_i(x_i)\Bigl(f_i(x) - \frac{\sum_j e_j(x_j)f_j(x)}{\sum_j e_j(x_j)}\Bigr).$$

The **divergence** of $G$ is

$$D_G(x) = \sum_i\int_{x_i}^{\hat x_i}\bigl(\log_{e_i}(v) - \log_{e_i}(x_i)\bigr)\,dv.$$

It is zero at $\hat x$ and positive at every other interior $x$, because each $\log_{e_i}$ is strictly increasing. For the Shahshahani metric it equals the KL divergence $D$.

A **local Lyapunov function** at $\hat x$ is a function that is zero at $\hat x$, positive at every other point of a neighbourhood of $\hat x$, and has negative derivative along the dynamic at those points.

**Theorem.** Let $G$ be a diagonal Riemannian metric on the simplex whose components have reciprocals that are escort functions (for example the Shahshahani metric). If the KL divergence is replaced by the divergence $D_G$ of $G$, then, for $\mathbb T = \mathbb R$, $D_G$ is again a local Lyapunov function for the corresponding adaptive dynamics at an ESS.

**Note on the source.** The source states this for a general metric, with the divergence $\sum_{i,j}\int_{x_i}^{\hat x_i}\bigl((\log G)_{ij}(v) - (\log G)_{ij}(\hat x_i)\bigr)\,dv$, where $(\log G)_{ij}(y) = \int_1^y G_{ij}(v)\,dv$. That expression is negative away from $\hat x$, even for the Shahshahani metric. So this page uses the escort divergence above, which is the divergence of the source's continuous escort result (after Harper 2011). It also keeps to diagonal metrics, for which the condition on the components has a meaning.

## Expansion

Escort and metric versions of the classical KL computation replace $\log$ by the escort logarithm $\int_1^x dv/e(v)$, and the same computation goes through. Here $\partial D_G/\partial x_i = -(\hat x_i - x_i)/e_i(x_i)$, so along the adaptive dynamics $\dot D_G = -\sum_i(\hat x_i - x_i)\bigl(f_i(x) - \sum_j e_jf_j/\sum_j e_j\bigr) = x\cdot f(x) - \hat x\cdot f(x)$, which is negative near an ESS.

## Sources

- Marc Harper, Dashiell E. A. Fryer, "Stability of Evolutionary Dynamics on Time Scales", arXiv (2012), arXiv:1210.5539. Section "Time-Scale Lyapunov functions for Adaptive Dynamics", Theorem 4, part 2; continuous escort case stated in Section "Time Scale Incentive Dynamics" before Theorem 3. <https://doi.org/10.48550/arXiv.1210.5539>. Published version: "Lyapunov Functions for Time-Scale Dynamics on Riemannian Geometries of the Simplex", Dynamic Games and Applications 5(3) (2015), 318–333, <https://doi.org/10.1007/s13235-014-0124-0>; locators above refer to the arXiv version.
