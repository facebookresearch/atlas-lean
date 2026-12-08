# Inversion map recovers the network parameters

This page asks when the explicit map $\Phi^{(-)}$ returns the parameters $(\mu,\lambda,p)$ of an excitatory-inhibitory binary network. The map takes as input the limits $(m,v,w)$ of the network's three moment estimators.

**Setting.** Let $0<\mu<\lambda<1$, where $\mu$ is the baseline firing probability and $1-\lambda$ is the interaction strength. Let $p\in(0,1)$ be the connection density. Let $r_\pm\in(0,1)$ with $r_++r_-=1$ be the asymptotic excitatory and inhibitory fractions. With $D=1-p(1-\lambda)(r_+-r_-)$, the true values are

$$m=\frac{\mu+(1-\lambda)pr_-}{D},\qquad v=(1-\lambda)^2p(1-p)\big((m-r_-)^2+r_+r_-\big),\qquad w=m(1-m)\frac{1+4(1-\lambda)^2p^2r_+r_-}{D^2},$$

which are the limits of the spatio-temporal mean, spatial variance and temporal variance of the spike trains.

For $(m,v,w)\in(0,1)\times(0,\infty)^2$, let $\kappa(m,w)=(r_+-r_-)^2w/(m(1-m))$ and, wherever the square root is real, let

$$d^{(-)}(m,w)=\frac{4r_+r_--\sqrt{(4r_+r_-)^2-4r_+r_-+\kappa(m,w)}}{4r_+r_--\kappa(m,w)}\quad\big(\kappa\ne4r_+r_-\big),\qquad d^{(-)}(m,w)=\frac1{8r_+r_-}\quad\big(\kappa=4r_+r_-\big),$$

a root of $[4r_+r_--\kappa]u^2-8r_+r_-u+1=0$, the equation that $u=D$ satisfies when $(m,w)$ are the true values. Set $\phi_1=[1-d^{(-)}(m,w)]^2/(r_+-r_-)^2$ if $r_+\ne1/2$ and $\phi_1=w/(m(1-m))-1$ if $r_+=1/2$ (candidates for $(1-\lambda)^2p^2$), and, where $\phi_1\ne0$, $\phi_2=1+v/\big([(m-r_-)^2+r_+r_-]\phi_1\big)$ (a candidate for $1/p$). Let $\mathcal M$ be the set of $(m,v,w)\in(0,1)\times(0,\infty)^2$ such that $w>m(1-m)$ if $r_+=1/2$, and such that $(4r_+r_-)^2-4r_+r_-+\kappa(m,w)\ge0$ and $\phi_1>0$ if $r_+\ne1/2$. On $\mathcal M$ these expressions are real and finite. Define on $\mathcal M$

$$\Phi^{(-)}(m,v,w)=\Big(m\big(1-(r_+-r_-)\sqrt{\phi_1}\big)-r_-\sqrt{\phi_1},\ \ 1-\phi_2\sqrt{\phi_1},\ \ \phi_2^{-1}\Big).$$

**Proposition.** If $r_+\ge1/2$, or $\kappa(m,w)\ge4r_+r_-$ at the true $(m,w)$, then $\Phi^{(-)}(m,v,w)=(\mu,\lambda,p)$. Here $(m,v,w)$ are the true values, and they then lie in $\mathcal M$.

## Sources

- Julien Chevallier, Eva Löcherbach and Guilherme Ost, "Inferring the dependence graph density of binary graphical models in high dimension", The Annals of Statistics 54 (2026), 861–881, <https://doi.org/10.1214/25-aos2592>; numbering as in arXiv:2406.07066: Proposition 2.2, item 2, and the inversion proposition of the appendix "Inversion of $\Psi$".
