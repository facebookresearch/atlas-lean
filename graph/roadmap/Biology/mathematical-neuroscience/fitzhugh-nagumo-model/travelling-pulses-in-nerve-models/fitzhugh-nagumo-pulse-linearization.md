# Moving-frame linearization at a FitzHugh–Nagumo pulse

Take $(\epsilon,\gamma,a)=(1/100,5,1/10)$ and $f(r)=r(r-a)(1-r)$. Let $S$ be $\mathbb R/128\mathbb Z$ or $\mathbb R$, and let $\phi=(\phi_1,\phi_2)$ with speed $c>0$ be the corresponding pulse from the existence statement. Thus $w(x,t)=\phi(x-ct)$ solves $\partial_t w_1=\partial_x^2w_1+f(w_1)-w_2$ and $\partial_t w_2=\epsilon(w_1-\gamma w_2)$. For $\mathbb K=\mathbb R$ or $\mathbb C$, let $X_{\mathbb K}$ be the space of bounded uniformly continuous functions $h:S\to\mathbb K^2$, with norm $\|h\|_\infty=\sup_{y\in S}\max_{j\in\{1,2\}}|h_j(y)|$. The linearization $L_\phi$ in the coordinate $y=x-ct$ has domain consisting of the $h\in X_{\mathbb K}$ for which $h_1',h_1'',h_2'$ exist and are bounded and uniformly continuous. Its action is

$$
L_\phi h=\begin{pmatrix} h_1''+ch_1'+f'(\phi_1)h_1-h_2\\ \epsilon h_1+ch_2'-\epsilon\gamma h_2\end{pmatrix},
$$

where primes on spatial functions denote differentiation in $y$.

## Depends on

- [Existence of travelling pulses for the FitzHugh–Nagumo equations](existence-of-travelling-pulse-solutions-of-the-fitzhugh-nagumo-equatio.md)

## Proof depends on

None.

## Sources

- G. Arioli and H. Koch, Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation, Nonlinear Analysis 113 (2015), 51–70, doi:10.1016/j.na.2014.09.023, Section 3.1, Eq. (3.3) and the definition of its operator domain.
