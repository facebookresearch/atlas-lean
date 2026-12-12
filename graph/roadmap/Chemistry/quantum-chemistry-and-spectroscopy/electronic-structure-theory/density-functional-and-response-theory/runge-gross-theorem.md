# Runge-Gross Theorem

For interacting electrons evolving from a fixed initial state, two time-dependent external potentials that are Taylor-expandable in time and differ by more than a purely time-dependent function produce different densities at all times immediately after the initial time.

Consider $N$ electrons with Hamiltonian $\hat H(t)=\hat T+\hat W+\sum_{i=1}^N v(\mathbf r_i,t)$ (atomic units, $\hat W$ a fixed interaction) and a fixed initial state $\Psi_0$ at time $t_0$, with initial density $n_0(\mathbf r)=n(\mathbf r,t_0)$. Let $v,v'$ be two real potentials with Taylor expansions $v(\mathbf r,t)=\sum_{k\ge0}v_k(\mathbf r)(t-t_0)^k$ and similarly for $v'$, convergent for $|t-t_0|<\tau$ with $\tau>0$. Let $\Psi(t),\Psi'(t)$ be the solutions started at $\Psi_0$, with densities $n,n'$ and current densities $\mathbf j,\mathbf j'$. Suppose $v-v'$ is not a function of $t$ alone, and let $k\ge0$ be the smallest index for which $w_k=v_k-v'_k$ is not constant in $\mathbf r$.

Assume $n_0>0$ almost everywhere.

**Theorem.** (a) $\partial_t^{k+1}(\mathbf j-\mathbf j')(\mathbf r,t_0)=-n_0(\mathbf r)\nabla w_k(\mathbf r)\,k!$, which is nonzero on a set of positive measure; hence the current densities differ. (b) Moreover

$$
\partial_t^{k+2}(n-n')(\mathbf r,t_0)=k!\,\nabla\cdot\big(n_0(\mathbf r)\nabla w_k(\mathbf r)\big).
$$

Assume in addition that $\int n_0|\nabla w_k|^2\,d\mathbf r<\infty$, that the surface term $\oint_{S_R}n_0\,w_k\nabla w_k\cdot d\mathbf S\to0$ as $R\to\infty$, and that $t\mapsto\int\varphi\,(n-n')(\mathbf r,t)\,d\mathbf r$ is $C^{k+2}$ near $t_0$ for test functions $\varphi$. Then the right side of (b) is not identically zero, and there is $\delta>0$ with $n(\cdot,t)\ne n'(\cdot,t)$ for every $t\in(t_0,t_0+\delta)$. Conversely, if $v'=v+c(t)$ then $\Psi'(t)=e^{-i\alpha(t)}\Psi(t)$ with $\alpha(t)=\int_{t_0}^tc(s)\,ds$ and $n'=n$. Thus the density determines the potential up to a purely time-dependent function and the state up to a time-dependent phase.

## Context

This theorem is the foundation of time-dependent density functional theory: it makes every observable a functional of the time-dependent density and the initial state. The decay condition on the surface term is essential; for non-decaying potentials or densities it can fail.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Heisenberg equation for the current gives $i\partial_t\mathbf j=\langle[\hat{\mathbf j},\hat H(t)]\rangle$; both evolutions start from $\Psi_0$, so the kinetic and interaction contributions cancel in $\partial_t^{l+1}(\mathbf j-\mathbf j')(t_0)$ for $l\le k$, leaving $-n_0\nabla w_k$ at order $k$ (lower orders vanish because $\nabla w_l=0$ for $l<k$). The continuity equation $\partial_tn=-\nabla\cdot\mathbf j$ turns this into (b). If $\nabla\cdot(n_0\nabla w_k)=0$, Green's identity gives $\int n_0|\nabla w_k|^2=\oint n_0w_k\nabla w_k\cdot d\mathbf S=0$, so $\nabla w_k=0$ a.e. where $n_0>0$, a contradiction. Testing against $\varphi$ with $\int\varphi\nabla\cdot(n_0\nabla w_k)\ne0$, Taylor's theorem with remainder gives a nonzero function on a right neighborhood of $t_0$. Prerequisites are existence and time-differentiability of the many-body propagator with time-dependent potentials, the commutator identities for $\hat n$ and $\hat{\mathbf j}$, and Green's identity under the stated decay.

## Sources

- E. Runge and E. K. U. Gross, Density-functional theory for time-dependent systems, Phys. Rev. Lett. 52 (1984) 997-1000. [doi:10.1103/PhysRevLett.52.997](https://doi.org/10.1103/PhysRevLett.52.997)
