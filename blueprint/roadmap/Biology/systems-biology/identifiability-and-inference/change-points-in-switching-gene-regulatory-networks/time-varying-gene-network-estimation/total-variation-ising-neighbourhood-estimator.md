# Total-variation Ising neighbourhood estimator

This page defines *TV*. It estimates jointly, over all time points, the neighbourhood of one node in a time-varying Ising network that is observed once per time point, when the parameters are piecewise constant in time with abrupt rewiring.

**Setting.** Observations $x^t\in\{-1,1\}^p$ arrive at times $t\in\mathcal T_n=\{1/n,2/n,\dots,1\}$, one sample per time point, for example binarized expression of $p$ genes over a developmental time course. They are drawn independently from time-varying pairwise Markov random fields (Ising models)

$$\mathbb P_{\theta^t}(x)=\frac1{Z(\theta^t)}\exp\Big(\sum_{(u,v)\in E^t}\theta^t_{uv}x_ux_v\Big).$$

Here $V=\{1,\dots,p\}$ is the node set and $E^t$ is the edge set of the graph $G^t=(V,E^t)$. The parameter vector is $\theta^t\in\mathbb R^{\binom p2}$, with $\theta^t_{uv}=0$ when $(u,v)\notin E^t$, and $Z(\theta^t)$ is the partition function. The parameters are piecewise constant in time, with abrupt rewiring. The goal is the graph $G^\tau=(V,E^\tau)$ at any $\tau\in[0,1]$, which is the nonzero pattern of $\theta^\tau$.

For a node $u$, let $\theta^t_u=(\theta^t_{uv})_{v\in V\setminus u}\in\mathbb R^{p-1}$ and $x_{\setminus u}=(x_v)_{v\in V\setminus u}$. The neighbourhood $S^\tau(u)=\{v:\theta^\tau_{uv}\ne0\}$ of node $u$ is read off from the conditional law of $x_u$ given the rest. This law is logistic, with log-likelihood

$$\gamma(\theta_u;x)=\log\mathbb P(x_u\mid x_{\setminus u};\theta_u)=x_u\langle\theta_u,x_{\setminus u}\rangle-\log\big(e^{\langle\theta_u,x_{\setminus u}\rangle}+e^{-\langle\theta_u,x_{\setminus u}\rangle}\big),$$

where $\theta_u\in\mathbb R^{p-1}$ and $\langle a,b\rangle=a'b$ is the dot product. So $-\gamma\ge0$ is the logistic loss, and it is convex in $\theta_u$. Neighbourhoods are estimated node by node and then symmetrized by AND or OR.

**Definition.** Fix regularization parameters $\lambda_1>0$ and $\lambda_{\rm TV}\ge0$. The *TV* estimator is a family $\{\hat\theta^t_u\}_{t\in\mathcal T_n}$ obtained jointly over $t\in\mathcal T_n$ as a minimizer

$$\{\hat\theta^t_u\}=\arg\min\Big\{-\sum_t\gamma(\theta^t_u;x^t)+\lambda_1\sum_t\|\theta^t_u\|_1+\lambda_{\rm TV}\sum_{v\ne u}\sum_{i=2}^n\big|\theta^{i/n}_{uv}-\theta^{(i-1)/n}_{uv}\big|\Big\}.$$

The minimum is taken over $\theta^t_u\in\mathbb R^{p-1}$ for each $t\in\mathcal T_n$, the sums over $t$ run over $\mathcal T_n$, the sum over $v$ runs over $V\setminus u$, and $\|\theta^t_u\|_1=\sum_{v\in V\setminus u}|\theta^t_{uv}|$. Because $-\gamma\ge0$ and $\lambda_1>0$, the objective is continuous, convex and coercive, so a minimizer exists. When there are several minimizers, the estimator is any one of them. This is a fused-lasso logistic regression.

**Remark on the sign.** The source's display of this objective, its Eq. (10), prints $+\gamma$ in place of $-\gamma$. The source defines $\gamma$ as a log-likelihood, calls this objective convex and a logistic-regression loss, and uses the negative weighted log-likelihood $-\sum_t w^\tau_t\gamma$ for *smooth* in its Eq. (8). Only $-\gamma$ agrees with this, so the page uses $-\gamma$.

## Expansion

The TV estimator encourages piecewise-constant coefficient paths and recovers change points in network structure.

## Sources

- M. Kolar, L. Song, A. Ahmed, E. P. Xing, "Estimating time-varying networks", arXiv:0812.5087 (2008), Section 2.2. <https://doi.org/10.48550/arXiv.0812.5087>
- Published version: M. Kolar, L. Song, A. Ahmed, E. P. Xing, "Estimating time-varying networks", Annals of Applied Statistics 4 (2010), 94–123, Section 2.2, <https://doi.org/10.1214/09-AOAS308>.
