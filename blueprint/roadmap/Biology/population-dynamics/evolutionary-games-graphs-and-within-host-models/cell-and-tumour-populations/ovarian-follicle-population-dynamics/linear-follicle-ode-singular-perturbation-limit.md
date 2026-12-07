# Linear follicle ODE: singular-perturbation limit

This page concerns a slow–fast compartmental ODE model of ovarian follicles, in which a slowly activated quiescent pool feeds fast growing stages. It asks how the growing stages behave as the time-scale ratio tends to zero when the follicles do not interact.

**Rescaled compartmental model.** Let $d\ge1$, let $x_0$ be the (rescaled) quiescent follicle pool and let $x_1,\dots,x_d$ be successive growing stages. With a small parameter $\varepsilon>0$ expressing that quiescent follicles are numerous and slowly activated while growth is fast, the solution $x=x^\varepsilon=(x_0^\varepsilon,\dots,x_d^\varepsilon)$ solves

$$
\frac{dx_0}{dt}=-\bigl(\lambda_0(x)+\mu_0(x)\bigr)x_0,\qquad \varepsilon\frac{dx_i}{dt}=\lambda_{i-1}(x)x_{i-1}-\bigl(\lambda_i(x)+\mu_i(x)\bigr)x_i,\quad i=1,\dots,d,
$$

with initial data $x_0(0)=x_0^{in}>0$ and $x_i(0)=x_i^{in}\ge0$ for $i\ge1$. The activation/maturation rates are $\lambda_i(x)=f_i/(1+K_{1,i}\sum_j\omega_{1,j}x_j)$ and the death rates are $\mu_i(x)=g_i(1+K_{2,i}\sum_j\omega_{2,j}x_j)$, with sums over $j=1,\dots,d$. Here $f_i,g_i,K_{1,i},K_{2,i}\ge0$ are constants ($f_d=0$) and $\omega_{1,j},\omega_{2,j}\in[0,1]$ are weights. The feedback terms $K$ express inhibition of activation and enhancement of death by growing follicles. Setting $\varepsilon=0$ gives a differential–algebraic limit in which the growing stages are at quasi-steady state driven by $x_0(t)$.

**Proposition (ODE, linear case, Proposition 1).** Assume no feedback ($K_{1,i}=K_{2,i}=0$ for all $i$) and $f_i+g_i>0$ for $i\ge1$. Then for every $\eta>0$, $\sup_{t>\eta}\max_{1\le i\le d}|x_i^\varepsilon(t)-\bar x_i(t)|\to0$ as $\varepsilon\to0$, where

$$
\bar x_0(t)=x_0^{in}e^{-(f_0+g_0)t},\qquad \bar x_i(t)=p_i\,\bar x_0(t),\qquad p_i=\prod_{j=0}^{i-1}\frac{f_j}{f_{j+1}+g_{j+1}} .
$$

## Expansion

In the linear case the fast subsystem is a lower-triangular linear system $\varepsilon\dot x=Ax+b(t)$ with $A$ having diagonal entries $-(f_i+g_i)<0$, so Tikhonov's theorem applies. After an initial layer of width $O(\varepsilon)$, the fast variables track the unique quasi-steady state $-A^{-1}b(t)$, which is $p_i\bar x_0(t)$ by forward substitution.

## Sources

- C. Bonnet, K. Chahour, F. Clément, M. Postel and R. Yvinec, "Multiscale population dynamics in reproductive biology: singular perturbation reduction in deterministic and stochastic models", arXiv:1903.08555 (2019), Section 2 (Convergence in the linear case), Proposition 1, <https://doi.org/10.48550/arXiv.1903.08555>.
