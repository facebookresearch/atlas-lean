# Consistency of the plug-in parameter estimator

This page is about estimating the parameters of a binary excitatory-inhibitory network on a random directed Erdős–Rényi graph, in particular its connection density. The data is one observed spike window. The estimator plugs three moment estimators into an explicit inversion map.

**Model.** Let $\theta_{ij}\sim\mathrm{Ber}(p)$ with $p\in(0,1)$, $1\le i,j\le N$, be i.i.d. (a directed Erdős–Rényi graph of synaptic connections). The neurons are split into excitatory and inhibitory sets $\mathcal P_+\sqcup\mathcal P_-=\{1,\dots,N\}$ with fractions $r^N_\pm=|\mathcal P_\pm|/N$ satisfying $|r^N_+-r_+|\vee|r^N_--r_-|\le K_0N^{-1}$ for some constants $r_\pm\in(0,1)$, $r_++r_-=1$, and a universal constant $K_0$ (for instance $|\mathcal P_+|=\lceil r_+N\rceil$ with $K_0=1$). Given $\theta$, the spike indicators $X_t=(X_{1,t},\dots,X_{N,t})\in\{0,1\}^N$ form a stationary Markov chain in which, given $X_{t-1}=x$, the $X_{i,t}$ are independent Bernoulli with

$$p_{\theta,i}(x)=\mu+(1-\lambda)\Big(\frac1N\sum_{j\in\mathcal P_+}\theta_{ij}x_j+\frac1N\sum_{j\in\mathcal P_-}\theta_{ij}(1-x_j)\Big),\qquad 0<\mu<\lambda<1 .$$

Write $\mathbb P$ for the joint law of $\theta$ and the chain. From one observed window $X_1,\dots,X_T$ ($\theta$ unobserved), with $Z_{i,t}=\sum_{s\le t}X_{i,s}$ (summed over $1\le s\le t$, so $\bar Z_0=0$) and $\bar Z_t=N^{-1}\sum_iZ_{i,t}$, define the spatio-temporal mean, spatial variance and temporal variance

$$\hat m=\frac{\bar Z_T}{T},\qquad \hat v=\frac{(T+1)N}{T^3}\Big[\frac1N\sum_iZ_{i,T}^2-\frac{T}{T+1}\big(\bar Z_T+\bar Z_T^2\big)\Big],\qquad \hat w=2\mathcal W_{2\Delta}-\mathcal W_\Delta,$$

where $\mathcal W_\Delta=\frac NT\sum_{k=1}^{\lfloor T/\Delta\rfloor}\big(\bar Z_{k\Delta}-\bar Z_{(k-1)\Delta}-\Delta\hat m\big)^2$ and $1\le\Delta\le\lfloor T/2\rfloor$.

With $D=1-p(1-\lambda)(r_+-r_-)$, the true values are

$$m=\frac{\mu+(1-\lambda)pr_-}{D},\qquad v=(1-\lambda)^2p(1-p)\big((m-r_-)^2+r_+r_-\big),\qquad w=m(1-m)\frac{1+4(1-\lambda)^2p^2r_+r_-}{D^2}.$$

**Inversion.** For an arbitrary $(m,v,w)\in(0,1)\times(0,\infty)^2$, let $\kappa(m,w)=(r_+-r_-)^2w/(m(1-m))$ and let

$$d^{(-)}(m,w)=\frac{4r_+r_--\sqrt{(4r_+r_-)^2-4r_+r_-+\kappa(m,w)}}{4r_+r_--\kappa(m,w)}\quad\big(\kappa\ne4r_+r_-\big),\qquad d^{(-)}(m,w)=\frac1{8r_+r_-}\quad\big(\kappa=4r_+r_-\big).$$

Set $\phi_1=[1-d^{(-)}(m,w)]^2/(r_+-r_-)^2$ if $r_+\ne1/2$ and $\phi_1=w/(m(1-m))-1$ if $r_+=1/2$, and $\phi_2=1+v/\big([(m-r_-)^2+r_+r_-]\phi_1\big)$. Define

$$\Phi^{(-)}(m,v,w)=\Big(m\big(1-(r_+-r_-)\sqrt{\phi_1}\big)-r_-\sqrt{\phi_1},\ \ 1-\phi_2\sqrt{\phi_1},\ \ \phi_2^{-1}\Big)$$

on the open set $\mathcal M^\circ$ of $(m,v,w)\in(0,1)\times(0,\infty)^2$ (with $w>m(1-m)$ if $r_+=1/2$) where $(4r_+r_-)^2-4r_+r_-+\kappa(m,w)>0$ and $\phi_1>0$.

**Theorem.** Suppose that $r_+\ge1/2$, or $\kappa(m,w)\ge4r_+r_-$ at the true $(m,w)$, and that the true $(m,v,w)$ lies in $\mathcal M^\circ$. Then there is $K=K(\lambda)$ such that for all $\varepsilon\in(0,1)$, $N\ge1$, $T\ge2$ and $1\le\Delta\le\lfloor T/2\rfloor$, $\Phi^{(-)}(\hat m,\hat v,\hat w)$ estimates $(\mu,\lambda,p)$ with error probability at most $\frac K\varepsilon\big(\frac{\sqrt N}{T}+\frac1{\sqrt N}+\frac{(1-\lambda)^\Delta}{\Delta}+\sqrt{\Delta/T}\big)$. Here the error probability is $\mathbb P\big(\|\Phi^{(-)}(\hat m,\hat v,\hat w)-(\mu,\lambda,p)\|_\infty\ge\varepsilon\big)$, and $\|\cdot\|_\infty$ is the largest absolute value of a coordinate. Choosing $\Delta\asymp\log T$ gives the rate $N^{-1/2}+N^{1/2}/T+(\log T/T)^{1/2}$.

## Expansion

Knowing the excitatory fraction (about $0.7$–$0.8$ in mammalian cortex) then lets the connection density be read off from spike trains alone.

## Sources

- Julien Chevallier, Eva Löcherbach and Guilherme Ost, "Inferring the dependence graph density of binary graphical models in high dimension", The Annals of Statistics 54 (2026), 861–881, <https://doi.org/10.1214/25-aos2592>; numbering as in arXiv:2406.07066: Corollary 2.4.
