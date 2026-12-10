# Geometric exit time for linear random iterations

This page concerns how long the iterates of a linear map with random multiplicative and additive Gaussian noise of the same small intensity stay in a small neighborhood of the origin. Such maps are used to study the linearized stochastic Poincaré map of a stable limit cycle perturbed by small white noise.

**Setting.** Consider an autonomous system $\dot y=f(y)$ in $\mathbb R^n$, $n\ge2$, with an exponentially stable periodic orbit $\mathcal O=\{u(\theta):\theta\in\mathbb R/\mathbb Z\}$ of period $1$. Here $u$ is a periodic solution with $\dot u(\theta)\neq0$ for all $\theta$. The system is perturbed by small white noise: $dy=f(y)\,dt+\sigma g(y)\,dW_t$, understood in the Itô sense, where $\sigma\ge0$ is the noise intensity and $W_t$ is a standard Wiener process in $\mathbb R^n$. The field $f$ is $C^2$ with partial derivatives up to second order uniformly bounded. The noise matrix $g(y)\in\mathbb R^{n\times n}$ is nondegenerate for every $y$, with $C^1$ entries whose partial derivatives are uniformly bounded. Nondegeneracy is needed for the bounds below: with noise along the orbit only, for instance $g(y)=f(y)$, the transversal noise $\hat\eta_n$ vanishes, the linearized map started at $0$ stays at $0$ and its exit time is infinite.

Write $d=n-1$. Near $\mathcal O$ use local coordinates $(\theta,\rho)$, given by $y=u(\theta)+Z(\theta)\rho$, with phase $\theta$ and transversal deviation $\rho\in\mathbb R^{d}$. Here the columns of $Z(\theta)\in\mathbb R^{n\times d}$ complete $v(\theta)=\dot u(\theta)/|\dot u(\theta)|$ to an orthonormal frame. Let $R(\theta)=Z(\theta)^{\top}Df(u(\theta))Z(\theta)-Z(\theta)^{\top}Z'(\theta)$, where $Df$ is the Jacobian of $f$. Let $X$, the fundamental matrix of the linearized transversal dynamics, be the solution of $\dot X(t)=R(t)X(t)$ with $X(0)=I$. Put $a(\theta)^{\top}=2|f(u(\theta))|^{-1}v(\theta)^{\top}\big(Df(u(\theta))\big)^{s}Z(\theta)$, where $M^{s}=(M+M^{\top})/2$ is the symmetric part of a matrix $M$. Put $b(t)^{\top}=-\int_0^t a(s)^{\top}X(s)X^{-1}(t)\,ds$, $k(\theta)=|f(u(\theta))|^{-2}g(u(\theta))^{\top}f(u(\theta))$ and $H(\theta)=g(u(\theta))^{\top}Z(\theta)$. For $n\ge1$ define the Gaussian Itô integrals over the $n$-th unit time interval
$$\hat\xi_n=\int_0^1k(s)^{\top}dW^{(n)}_s,\quad \hat\eta_n=\int_0^1X(1)X^{-1}(s)H(s)^{\top}dW^{(n)}_s,\quad \zeta_n=\hat\xi_n-b(1)^{\top}\hat\eta_n,$$
where $W^{(n)}_s=W_{n-1+s}-W_{n-1}$. The pairs $(\zeta_n,\hat\eta_n)$, $n\ge1$, are i.i.d. Let $\Sigma$ be the covariance matrix of $\hat\eta_1$, which is nondegenerate because $g(y)$ is.

Put $A=X(1)$, and let $B_0=X^{-1}(1)\dot X(1)$ be the matrix obtained by multiplying the inverse of $X(1)$ with the time derivative $\dot X(1)$ of $X$ at $t=1$. The *stochastic Poincaré map* $\rho_n\mapsto\rho_{n+1}$ is defined by successive returns of the phase to the section $\theta=0$, which is the same as $\theta=1$. To leading order it has the form

$$\bar\rho=A(I+\sigma B_0\zeta)\rho+\sigma\hat\eta+O(\sigma^2,|\rho|^2),$$

where $\bar\rho$ is the image of $\rho$ and $\zeta,\hat\eta$ are the integrals of one period, so the noise is both additive and multiplicative. Dropping the terms $O(\sigma^2,|\rho|^2)$ gives the *linearized stochastic Poincaré map* $\varrho_n=A(I+\sigma B_0\zeta_n)\varrho_{n-1}+\sigma\hat\eta_n$, $n\ge1$.

Assume $\rho(A)<1-\epsilon$ for some $\epsilon\in(0,1)$, where $\rho(A)$ is the spectral radius of $A$. Then there is a vector norm $|\cdot|_0$ on $\mathbb R^d$ (the *adapted norm*) with $|Ax|_0\le(1-\epsilon)|x|_0$ for all $x$. For $h>0$ let $D_h=\{x\in\mathbb R^d:|x|_0\le h\}$. The first exit time of a sequence $(x_n)$ from $D_h$ is the least $n$ with $x_n\notin D_h$. $P$ denotes probability, and $O(\sigma^2)$ denotes a term bounded by a constant times $\sigma^2$. A positive-integer random variable $\tau$ is *asymptotically geometric with parameter* $p\in(0,1)$ if $P(\tau=n)/P(\tau\ge n)\to p$ as $n\to\infty$. In the theorem, $\sigma_0>0$ is an upper threshold on the noise intensity $\sigma$ that is at most a constant times $\epsilon$, written $\sigma_0=O(\epsilon)$.

**Theorem.** Let $B,G\in\mathbb R^{d\times d}$ with $G$ nondegenerate, let $\xi_n\in\mathbb R$ and $\eta_n\in\mathbb R^d$ be independent i.i.d. standard normal sequences, and let
$$y_n=A(I+\sigma\xi_nB)\,y_{n-1}+\sigma G\eta_n,\qquad n\ge1,$$
with the same noise intensity $\sigma>0$ in both noise terms. Fix $h>0$. There are a threshold $\sigma_0=O(\epsilon)$ and constants $C_1,\dots,C_4>0$, independent of $\sigma$, such that for every $y_0\in D_h$ and $\sigma\in(0,\sigma_0)$ the first exit time $\tau$ of $(y_n)$ from $D_h$ is asymptotically geometric with parameter $p$ satisfying
$$C_1\sigma e^{-C_2/\sigma^2}\big(1+O(\sigma^2)\big)\le p\le C_3\sigma e^{-C_4/\sigma^2}\big(1+O(\sigma^2)\big).$$
If moreover $\zeta_1$ and $\hat\eta_1$ are independent, then with $B=sB_0$, where $s$ is the standard deviation of $\zeta_1$, and $G=\Sigma^{1/2}$, the positive definite square root of $\Sigma$, this class contains the linearized stochastic Poincaré map $\varrho_n=A(I+\sigma B_0\zeta_n)\varrho_{n-1}+\sigma\hat\eta_n$. So its exit time from $D_h$, started at $\varrho_0=0$, obeys the same bounds for $\sigma\in(0,\sigma_0)$.

## Proof sketch

Away from the cycle the deterministic flow contracts, so an exit from $D_h$ needs a large deviation built up over many returns. Each return is close to a Gaussian autoregression $y_{n}\approx Ay_{n-1}+\sigma G\eta_n$, whose stationary law has covariance of order $\sigma^2$. The chance of leaving a ball of fixed radius in one step is therefore of order $e^{-c/\sigma^2}$ for some constant $c>0$. Successive attempts are almost independent, which makes the exit time asymptotically geometric. Multiplicative noise changes only the constants.

## Sources

- Pawel Hitczenko and Georgi S. Medvedev, "The Poincaré Map of Randomly Perturbed Periodic Motion", *Journal of Nonlinear Science* 23 (2013), 835–861, <https://doi.org/10.1007/s00332-013-9170-9>. Preprint version: arXiv:1206.0380 (2012), Theorem 4.1 and Remark 4.2 (with Theorem 2.6 as a particular case), <https://doi.org/10.48550/arXiv.1206.0380>.
