# Moment estimators of connection density in excitatory-inhibitory binary networks

**Model.** Let $\theta_{ij}\sim\mathrm{Ber}(p)$ with $p\in(0,1)$, $1\le i,j\le N$, be i.i.d. (a directed Erdős–Rényi graph of synaptic connections). The neurons are split into excitatory and inhibitory sets $\mathcal P_+\sqcup\mathcal P_-=\{1,\dots,N\}$ with fractions $r^N_\pm=|\mathcal P_\pm|/N$ satisfying $|r^N_+-r_+|\vee|r^N_--r_-|\le K_0N^{-1}$ for some constants $r_\pm\in(0,1)$, $r_++r_-=1$, and a universal constant $K_0$ (for instance $|\mathcal P_+|=\lceil r_+N\rceil$ with $K_0=1$). Given $\theta$, the spike indicators $X_t=(X_{1,t},\dots,X_{N,t})\in\{0,1\}^N$ form a stationary Markov chain in which, given $X_{t-1}=x$, the $X_{i,t}$ are independent Bernoulli with

$$p_{\theta,i}(x)=\mu+(1-\lambda)\Big(\frac1N\sum_{j\in\mathcal P_+}\theta_{ij}x_j+\frac1N\sum_{j\in\mathcal P_-}\theta_{ij}(1-x_j)\Big),\qquad 0<\mu<\lambda<1 .$$

From one observed window $X_1,\dots,X_T$ ($\theta$ unobserved), with $Z_{i,t}=\sum_{s\le t}X_{i,s}$ and $\bar Z_t=N^{-1}\sum_iZ_{i,t}$, define the spatio-temporal mean, spatial variance and temporal variance

$$\hat m=\frac{\bar Z_T}{T},\qquad \hat v=\frac{(T+1)N}{T^3}\Big[\frac1N\sum_iZ_{i,T}^2-\frac{T}{T+1}\big(\bar Z_T+\bar Z_T^2\big)\Big],\qquad \hat w=2\mathcal W_{2\Delta}-\mathcal W_\Delta,$$

where $\mathcal W_\Delta=\frac NT\sum_{k=1}^{\lfloor T/\Delta\rfloor}\big(\bar Z_{k\Delta}-\bar Z_{(k-1)\Delta}-\Delta\hat m\big)^2$ and $1\le\Delta\le\lfloor T/2\rfloor$.

**Theorem.** There is $K=K(\lambda)$ such that for all $\varepsilon\in(0,1)$, $N\ge1$, $T\ge2$,

$$\mathbb P(|\hat m-m|\ge\varepsilon)\le\tfrac K\varepsilon\big(\tfrac1{\sqrt{TN}}+\tfrac1N\big),\quad \mathbb P(|\hat v-v|\ge\varepsilon)\le\tfrac K\varepsilon\big(\tfrac{\sqrt N}{T}+\tfrac1{\sqrt N}\big),\quad \mathbb P(|\hat w-w|\ge\varepsilon)\le\tfrac K\varepsilon\big(\tfrac1N+\tfrac{(1-\lambda)^\Delta}{\Delta}+\sqrt{\tfrac\Delta T}\big),$$

where, with $D=1-p(1-\lambda)(r_+-r_-)$,

$$m=\frac{\mu+(1-\lambda)pr_-}{D},\qquad v=(1-\lambda)^2p(1-p)\big((m-r_-)^2+r_+r_-\big),\qquad w=m(1-m)\frac{1+4(1-\lambda)^2p^2r_+r_-}{D^2}.$$

**Inversion.** Let $\kappa(m,w)=(r_+-r_-)^2w/(m(1-m))$ and let

$$d^{(-)}(m,w)=\frac{4r_+r_--\sqrt{(4r_+r_-)^2-4r_+r_-+\kappa(m,w)}}{4r_+r_--\kappa(m,w)}\quad\big(\kappa\ne4r_+r_-\big),\qquad d^{(-)}(m,w)=\frac1{8r_+r_-}\quad\big(\kappa=4r_+r_-\big),$$

a root of $[4r_+r_--\kappa]u^2-8r_+r_-u+1=0$, the equation that $u=D$ satisfies when $(m,w)$ are the true values. Set $\phi_1=[1-d^{(-)}(m,w)]^2/(r_+-r_-)^2$ if $r_+\ne1/2$ and $\phi_1=w/(m(1-m))-1$ if $r_+=1/2$ (candidates for $(1-\lambda)^2p^2$), and $\phi_2=1+v/\big([(m-r_-)^2+r_+r_-]\phi_1\big)$ (a candidate for $1/p$). Define

$$\Phi^{(-)}(m,v,w)=\Big(m\big(1-(r_+-r_-)\sqrt{\phi_1}\big)-r_-\sqrt{\phi_1},\ \ 1-\phi_2\sqrt{\phi_1},\ \ \phi_2^{-1}\Big)$$

on the open set $\mathcal M^\circ$ of $(m,v,w)\in(0,1)\times(0,\infty)^2$ (with $w>m(1-m)$ if $r_+=1/2$) where $(4r_+r_-)^2-4r_+r_-+\kappa(m,w)>0$ and $\phi_1>0$; there this map is $C^1$. The source asserts $C^1$ on all of $(0,1)\times(0,\infty)^2$, but for $r_+\ne1/2$ the square root is not real when $w<4r_+r_-\,m(1-m)$, and $\phi_2$ divides by $\phi_1=0$ where $d^{(-)}=1$. If $r_+\ge1/2$, or $\kappa(m,w)\ge4r_+r_-$ at the true $(m,w)$, then $\Phi^{(-)}(m,v,w)=(\mu,\lambda,p)$. So, when the true $(m,v,w)$ lies in $\mathcal M^\circ$, $\Phi^{(-)}(\hat m,\hat v,\hat w)$ estimates $(\mu,\lambda,p)$ with error probability at most $\frac K\varepsilon\big(\frac{\sqrt N}{T}+\frac1{\sqrt N}+\frac{(1-\lambda)^\Delta}{\Delta}+\sqrt{\Delta/T}\big)$; choosing $\Delta\asymp\log T$ gives the rate $N^{-1/2}+N^{1/2}/T+(\log T/T)^{1/2}$.

## Expansion

In the mean-field limit each neuron's firing probability is driven by the population activity, so $m$ solves the linear fixed point $m=\mu+(1-\lambda)p(r_+m+r_-(1-m))$. The spread of individual firing rates across neurons comes from the randomness of each neuron's in-degree, which is $p(1-p)$-sized and gives the spatial variance $v$; the fluctuations of the population average over time blocks give $w$, inflated by the network feedback factor $D^{-2}$. Correlations between $X_{i,t}$ and $X_{j,s}$ for fixed $\theta$ are controlled by a backward regeneration (perfect simulation) construction in which each spike is traced back through coalescing random walks that die at rate $\lambda$; two walkers meet with probability $O((1-\lambda)^{|t-s|}/N)$, which makes all three statistics concentrate. Knowing the excitatory fraction (about $0.7$–$0.8$ in mammalian cortex) then lets the connection density be read off from spike trains alone.

## Sources

- Julien Chevallier, Eva Löcherbach and Guilherme Ost, "Inferring the dependence graph density of binary graphical models in high dimension", The Annals of Statistics 54 (2026), 861–881, <https://doi.org/10.1214/25-aos2592>; numbering as in arXiv:2406.07066: Section 2 (model, estimators, Theorem 2.1, Proposition 2.2, Corollary 2.4), Proposition 3.5 and the appendix "Inversion of $\Psi$" (definitions of $d^{(-)}$ and $\Phi^{(-)}$, and its propositions on smoothness and inversion).
