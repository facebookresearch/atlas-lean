# Inversion map from moment limits to parameters

This page defines an explicit map. The map turns the moment limits $(m,v,w)$ of an excitatory-inhibitory binary network back into the network's parameters. The page also defines the open set on which the map is taken.

**Setting.** Let $r_\pm\in(0,1)$ with $r_++r_-=1$ be the asymptotic fractions of excitatory and inhibitory neurons. Let $(m,v,w)$ be an arbitrary point of $(0,1)\times(0,\infty)^2$.

**Definition.** Let $\kappa(m,w)=(r_+-r_-)^2w/(m(1-m))$ and, wherever the square root is real, let

$$d^{(-)}(m,w)=\frac{4r_+r_--\sqrt{(4r_+r_-)^2-4r_+r_-+\kappa(m,w)}}{4r_+r_--\kappa(m,w)}\quad\big(\kappa\ne4r_+r_-\big),\qquad d^{(-)}(m,w)=\frac1{8r_+r_-}\quad\big(\kappa=4r_+r_-\big),$$

a root of $[4r_+r_--\kappa]u^2-8r_+r_-u+1=0$. Set $\phi_1=[1-d^{(-)}(m,w)]^2/(r_+-r_-)^2$ if $r_+\ne1/2$ and $\phi_1=w/(m(1-m))-1$ if $r_+=1/2$, and, where $\phi_1\ne0$, $\phi_2=1+v/\big([(m-r_-)^2+r_+r_-]\phi_1\big)$. Let $\mathcal M^\circ$ be the open set defined by cases. If $r_+=1/2$, $\mathcal M^\circ$ is the set of $(m,v,w)\in(0,1)\times(0,\infty)^2$ with $w>m(1-m)$, which is where $\phi_1>0$. If $r_+\ne1/2$, $\mathcal M^\circ$ is the set of $(m,v,w)\in(0,1)\times(0,\infty)^2$ where $(4r_+r_-)^2-4r_+r_-+\kappa(m,w)>0$ (equivalently $w>4r_+r_-\,m(1-m)$) and $\phi_1>0$. On $\mathcal M^\circ$ define

$$\Phi^{(-)}(m,v,w)=\Big(m\big(1-(r_+-r_-)\sqrt{\phi_1}\big)-r_-\sqrt{\phi_1},\ \ 1-\phi_2\sqrt{\phi_1},\ \ \phi_2^{-1}\Big)$$

and there this map is $C^1$.

The source asserts $C^1$ on all of $(0,1)\times(0,\infty)^2$, but for $r_+\ne1/2$ the square root is not real when $w<4r_+r_-\,m(1-m)$, and $\phi_2$ divides by $\phi_1=0$ where $d^{(-)}=1$.

## Sources

- Julien Chevallier, Eva Löcherbach and Guilherme Ost, "Inferring the dependence graph density of binary graphical models in high dimension", The Annals of Statistics 54 (2026), 861–881, <https://doi.org/10.1214/25-aos2592>; numbering as in arXiv:2406.07066: appendix "Inversion of $\Psi$" (definitions of $d^{(-)}$, $\phi_1$, $\phi_2$ and $\Phi^{(-)}$, and the proposition that $\Phi^{(-)}$ is $C^1$).
