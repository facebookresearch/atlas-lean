# Hazard bound for the full stochastic Poincaré map

This page concerns the first exit time from a small neighborhood of the origin for the full nonlinear stochastic Poincaré map of a stable limit cycle perturbed by small white noise. It asks how likely an exit is at the next return, given that no exit has happened yet.

**Setting.** Consider an autonomous system $\dot y=f(y)$ in $\mathbb R^n$ with an exponentially stable periodic orbit $\mathcal O=\{u(\theta):\theta\in\mathbb R/\mathbb Z\}$ of period $1$. Here $u$ is a periodic solution with $\dot u(\theta)\neq0$ for all $\theta$. The system is perturbed by small white noise: $dy=f(y)\,dt+\sigma g(y)\,dW_t$, understood in the Itô sense, where $\sigma\ge0$ is the noise intensity and $W_t$ is a standard Wiener process in $\mathbb R^n$. The field $f$ is $C^2$ with partial derivatives up to second order uniformly bounded. The noise matrix $g(y)\in\mathbb R^{n\times n}$ is nondegenerate for every $y$, with $C^1$ entries whose partial derivatives are uniformly bounded.

Write $d=n-1$. Near $\mathcal O$ use local coordinates $(\theta,\rho)$, given by $y=u(\theta)+Z(\theta)\rho$, with phase $\theta$ and transversal deviation $\rho\in\mathbb R^{d}$. Here the columns of $Z(\theta)\in\mathbb R^{n\times d}$ complete $v(\theta)=\dot u(\theta)/|\dot u(\theta)|$ to an orthonormal frame. Let $R(\theta)=Z(\theta)^{\top}Df(u(\theta))Z(\theta)-Z(\theta)^{\top}Z'(\theta)$, where $Df$ is the Jacobian of $f$. Let $X$, the fundamental matrix of the linearized transversal dynamics, be the solution of $\dot X(t)=R(t)X(t)$ with $X(0)=I$. Put $a(\theta)^{\top}=2|f(u(\theta))|^{-1}v(\theta)^{\top}\big(Df(u(\theta))\big)^{s}Z(\theta)$, where $M^{s}=(M+M^{\top})/2$ is the symmetric part of a matrix $M$. Put $b(t)^{\top}=-\int_0^t a(s)^{\top}X(s)X^{-1}(t)\,ds$, $k(\theta)=|f(u(\theta))|^{-2}g(u(\theta))^{\top}f(u(\theta))$ and $H(\theta)=g(u(\theta))^{\top}Z(\theta)$. Over one period define the Gaussian Itô integrals $\xi=\int_0^1k(s)^{\top}dW_s$, $\eta=\int_0^1X(1)X^{-1}(s)H(s)^{\top}dW_s$ and $\zeta=\xi-b(1)^{\top}\eta$.

The *stochastic Poincaré map* $\rho_n\mapsto\rho_{n+1}$ is defined by successive returns of the phase to the section $\theta=0$, which is the same as $\theta=1$. A trajectory starts on the section with deviation $\rho_0$ at time $0$. Its first return time is $\tau_\sigma=\inf\{t>1/2:\theta_t=1\}$, and $\rho_1$ is the deviation at that time. The deviation $\rho_{n+1}$ is obtained from $\rho_n$ in the same way. To leading order the map has the form

$$\bar\rho=A(I+\sigma B\zeta)\rho+\sigma\eta+O(\sigma^2,|\rho|^2),\qquad A=X(1),\ B=X^{-1}(1)\dot X(1),$$

where $\bar\rho$ is the image of $\rho$, so the noise is both additive and multiplicative. The iterates $\rho_n$ of the map itself, with the higher-order terms kept, form the *full* stochastic Poincaré map.

Assume $\rho(A)<1-\epsilon$ for some $\epsilon\in(0,1)$, where $\rho(A)$ is the spectral radius of $A$. Then there is a vector norm $|\cdot|_0$ on $\mathbb R^d$ (the *adapted norm*) with $|Ax|_0\le(1-\epsilon)|x|_0$ for all $x$. For $h>0$ let $D_h=\{x\in\mathbb R^d:|x|_0\le h\}$. The first exit time of a sequence $(x_n)$ from $D_h$ is the least $n$ with $x_n\notin D_h$, and $P$ denotes probability.

**Theorem.** Fix $h>0$. Let $(\rho_n)$ be the full stochastic Poincaré map started at $\rho_0=0$ and $\bar\tau$ its first exit time from $D_h$. There is a positive threshold $\sigma_0=O(\epsilon)$ on the noise intensity such that, for $\sigma\in(0,\sigma_0)$ and every $n\ge1$,
$$\frac{P(\bar\tau=n+1)}{P(\bar\tau\ge n+1)}\le p,\qquad 0\le p\le C(\sigma h^2)^{2/3},$$
with $C>0$ independent of $\sigma$ and $h$.

## Proof sketch

For the full map the nonlinear terms are compared with the linearization step by step. This yields only the hazard bound of order $(\sigma h^2)^{2/3}$.

## Sources

- Pawel Hitczenko and Georgi S. Medvedev, "The Poincaré Map of Randomly Perturbed Periodic Motion", *Journal of Nonlinear Science* 23 (2013), 835–861, <https://doi.org/10.1007/s00332-013-9170-9>. Preprint version: arXiv:1206.0380 (2012), Theorem 2.7, <https://doi.org/10.48550/arXiv.1206.0380>.
