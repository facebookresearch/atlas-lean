# Kernel-smoothed Ising neighbourhood estimator

This page defines *smooth*. It is the kernel-smoothed estimator of the neighbourhood of one node at one time point in a time-varying Ising network that is observed once per time point, when the parameters vary smoothly in time.

**Setting.** Observations $x^t\in\{-1,1\}^p$ arrive at times $t\in\mathcal T_n=\{1/n,2/n,\dots,1\}$, one sample per time point, for example binarized expression of $p$ genes over a developmental time course. They are drawn independently from time-varying pairwise Markov random fields (Ising models)

$$\mathbb P_{\theta^t}(x)=\frac1{Z(\theta^t)}\exp\Big(\sum_{(u,v)\in E^t}\theta^t_{uv}x_ux_v\Big).$$

Here $V=\{1,\dots,p\}$ is the node set and $E^t$ is the edge set of the graph $G^t=(V,E^t)$. The parameter vector is $\theta^t\in\mathbb R^{\binom p2}$, with $\theta^t_{uv}=0$ when $(u,v)\notin E^t$, and $Z(\theta^t)$ is the partition function. The parameters vary smoothly in time. The goal is the graph $G^\tau=(V,E^\tau)$ at any $\tau\in[0,1]$, which is the nonzero pattern of $\theta^\tau$.

For a node $u$, let $\theta_u=(\theta_{uv})_{v\in V\setminus u}\in\mathbb R^{p-1}$ and $x_{\setminus u}=(x_v)_{v\in V\setminus u}$. The neighbourhood $S^\tau(u)=\{v:\theta^\tau_{uv}\ne0\}$ of node $u$ is read off from the conditional law of $x_u$ given the rest. This law is logistic, with log-likelihood

$$\gamma(\theta_u;x)=\log\mathbb P(x_u\mid x_{\setminus u};\theta_u)=x_u\langle\theta_u,x_{\setminus u}\rangle-\log\big(e^{\langle\theta_u,x_{\setminus u}\rangle}+e^{-\langle\theta_u,x_{\setminus u}\rangle}\big),$$

where $\langle a,b\rangle=a'b$ is the dot product. Neighbourhoods are estimated node by node and then symmetrized by AND or OR.

**Definition.** Fix a symmetric nonnegative kernel $K$, a bandwidth $h>0$ and a regularization parameter $\lambda_1\ge0$. Let $K_h(\cdot)=K(\cdot/h)$ and use the weights $w^\tau_t=K_h(t-\tau)/\sum_{t'}K_h(t'-\tau)$, where the sum runs over $t'\in\mathcal T_n$. The *smooth* estimator of $\theta^\tau_u$ is

$$\hat\theta^\tau_u=\arg\min_{\theta_u\in\mathbb R^{p-1}}\Big\{-\sum_{t\in\mathcal T_n}w^\tau_t\,\gamma(\theta_u;x^t)+\lambda_1\|\theta_u\|_1\Big\},$$

where $\|\theta_u\|_1=\sum_{v\in V\setminus u}|\theta_{uv}|$. This is a weighted $\ell_1$-penalized logistic regression.

## Expansion

Kernel reweighting borrows strength from neighbouring time points. With bandwidth $h$, the effective sample size at $\tau$ is of order $nh$, at the price of a bias from parameter drift within the window. Applied to developmental gene-expression time courses of *Drosophila melanogaster*, the method reveals rewiring of the inferred regulatory network across the life cycle.

Section 5 of the source also quotes a sparsistency theorem for *smooth* from the companion analysis of Kolar and Xing (arXiv:0907.2337). That proof has no refereed version, so the page does not state it.

## Sources

- M. Kolar, L. Song, A. Ahmed, E. P. Xing, "Estimating time-varying networks", arXiv:0812.5087 (2008), Section 2.1. <https://doi.org/10.48550/arXiv.0812.5087>
- Published version: M. Kolar, L. Song, A. Ahmed, E. P. Xing, "Estimating time-varying networks", Annals of Applied Statistics 4 (2010), 94–123, Section 2.1, <https://doi.org/10.1214/09-AOAS308>.
