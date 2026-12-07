# Linear stochastic follicle model: Poisson limit

This page concerns a stochastic individual-based version of the slow–fast follicle model, with Poisson activation, maturation and death events. It asks for the law of the quiescent pool and of each growing stage at a fixed time as the time-scale ratio tends to zero when the follicles do not interact.

**Stochastic follicle model.** Let $d\ge1$ and let $\varepsilon>0$ be a small parameter expressing that quiescent follicles are numerous and slowly activated while growth is fast. In the stochastic version, follicles are individuals in a quiescent stage $0$ or in successive growing stages $1,\dots,d$. They undergo activation, stage transitions and death as independent Poisson events. Let $X_i^\varepsilon(t)$ be the number of follicles in stage $i\ge1$ at time $t$. The quiescent count is scaled as $X_0^\varepsilon/\varepsilon$, so $X_0^\varepsilon(t)$ is $\varepsilon$ times the number of quiescent follicles. Write $X^\varepsilon=(X_0^\varepsilon,\dots,X_d^\varepsilon)$.

The events have the rates of the rescaled ODE model. A quiescent follicle is activated into stage $1$ at rate $\lambda_0(X^\varepsilon)$ and dies at rate $\mu_0(X^\varepsilon)$. A follicle in stage $i\ge1$ moves to stage $i+1$ at rate $\lambda_i(X^\varepsilon)/\varepsilon$ and dies at rate $\mu_i(X^\varepsilon)/\varepsilon$. Here $\lambda_i(x)=f_i/(1+K_{1,i}\sum_j\omega_{1,j}x_j)$ and $\mu_i(x)=g_i(1+K_{2,i}\sum_j\omega_{2,j}x_j)$, with sums over $j=1,\dots,d$, constants $f_i,g_i,K_{1,i},K_{2,i}\ge0$ ($f_d=0$) and weights $\omega_{1,j},\omega_{2,j}\in[0,1]$. The feedback terms $K$ express inhibition of activation and enhancement of death by growing follicles. Without feedback means $K_{1,i}=K_{2,i}=0$ for all $i$. The condition $f_i+g_i>0$ is required for $i=1,\dots,d$.

Initially $X_0^{\varepsilon,in}/\varepsilon,X_1^{\varepsilon,in},\dots,X_d^{\varepsilon,in}$ are independent Poisson with means $x_0^{in}/\varepsilon,x_1^{in},\dots,x_d^{in}$, where $x_0^{in}>0$ and $x_i^{in}\ge0$. Write

$$
\bar x_0(t)=x_0^{in}e^{-(f_0+g_0)t},\qquad p_i=\prod_{j=0}^{i-1}\frac{f_j}{f_{j+1}+g_{j+1}},\quad i=1,\dots,d .
$$

**Proposition (stochastic, linear case, Proposition 3).** Let the initial data be Poisson as above. Without feedback and with $f_i+g_i>0$, for every $t>0$, $X_0^\varepsilon(t)\to\bar x_0(t)$ in law and each $X_i^\varepsilon(t)$ converges in law to a Poisson random variable with mean $p_i\bar x_0(t)$.

(Proposition 2 is the analogous uniform convergence for the age- or maturity-structured transport PDE model.)

## Expansion

For the stochastic model, the probability generating function solves a linear first-order PDE whose characteristics are explicit. With Poisson initial data, it remains a product of Poisson generating functions with means solving the linear rescaled ODE system. These means converge to $\bar x_0$ for the slow pool (law of large numbers in $1/\varepsilon$) and to $p_i\bar x_0$ for each stage.

## Sources

- C. Bonnet, K. Chahour, F. Clément, M. Postel and R. Yvinec, "Multiscale population dynamics in reproductive biology: singular perturbation reduction in deterministic and stochastic models", arXiv:1903.08555 (2019), Section 4 (Convergence in the linear case), Proposition 3, <https://doi.org/10.48550/arXiv.1903.08555>.
