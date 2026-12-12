# Steinwart-Scovel fast rates for SVMs with Gaussian kernels

Under Tsybakov's noise condition and a geometric noise condition near the decision boundary, Gaussian-kernel SVMs learn at explicit rates that can exceed $n^{-1/2}$ without smoothness of $\eta$.

**Theorem (Steinwart–Scovel).** Let $X$ be the closed unit ball of $\mathbb R^d$ and $P$ a distribution on $X\times\{-1,1\}$ with $\eta(x)=P(y=1\mid x)$. Let $X_{-1}=\{\eta<1/2\}$, $X_1=\{\eta>1/2\}$, $X_0=\{\eta=1/2\}$ and

$$
\tau_x=\begin{cases}d(x,X_0\cup X_1), & x\in X_{-1},\\ d(x,X_0\cup X_{-1}), & x\in X_1,\\ 0, & x\in X_0,\end{cases}
$$

with $d$ the Euclidean distance to a set. Assume $P$ has Tsybakov noise exponent $q\in[0,\infty]$: for $q<\infty$, $P_X(|2\eta-1|\le t)\le Ct^{q}$ for all small $t>0$; for $q=\infty$, $|2\eta-1|\ge c>0$ $P_X$-almost surely for some $c$ (an essential gap); and geometric noise exponent $\alpha\in(0,\infty)$:

$$
\int_X|2\eta(x)-1|\exp\!\big(-\tau_x^2/t\big)\,P_X(dx)\le C\,t^{\alpha d/2}\qquad(t>0).
$$

Define

$$
\beta=\begin{cases}\dfrac{\alpha}{2\alpha+1}, & \alpha\le\dfrac{q+2}{2q},\\[2mm] \dfrac{2\alpha(q+1)}{2\alpha(q+2)+3q+4}, & \text{otherwise},\end{cases}
$$

$\lambda_n=n^{-(\alpha+1)\beta/\alpha}$ and $\sigma_n=n^{\beta/(\alpha d)}$. Then for every $\varepsilon>0$ there is $C>0$ such that for all $x\ge1$ and $n\ge1$ the hinge-loss SVM without offset with Gaussian kernel $k_{\sigma_n}(x,x')=\exp(-\sigma_n^2\|x-x'\|^2)$ and regularization $\lambda_n$ satisfies

$$
\Pr\nolimits^*\big(\mathcal R_P(f_{T,\lambda_n})\le\mathcal R_P^*+Cx^2n^{-\beta+\varepsilon}\big)\ge1-e^{-x},
$$

where $\Pr^*$ is the outer probability of $P^n$. The same holds for the SVM with offset. Endpoint conventions: for $q=0$ the threshold $(q+2)/(2q)$ is read as $+\infty$, so the first branch $\beta=\alpha/(2\alpha+1)$ applies for every $\alpha$; for $q=\infty$ the threshold is $1/2$ and the second branch is read as its limit $2\alpha/(2\alpha+3)$. Since $\varepsilon>0$ is arbitrary, the rate $n^{-\beta+\varepsilon}$ beats $n^{-1/2}$ for small enough $\varepsilon$ iff $\beta>1/2$, i.e. iff $\alpha>(3q+4)/(2q)$ (read as $\alpha>3/2$ for $q=\infty$, and never for $q=0$).

## Expansion

Define the Tsybakov and geometric noise exponents, the latter through the distance function $\tau_x$ in the display. Bound the approximation error function $a_\sigma(\lambda)$ of the Gaussian RKHS for the hinge loss by convolving $\operatorname{sign}(2\eta-1)$ with a Gaussian, which is where the geometric noise integral enters. Bound the estimation error using covering numbers of Gaussian RKHS balls depending on both $\varepsilon$ and $\sigma$, and a variance bound for the hinge loss derived from Tsybakov's condition. Choose $\lambda_n,\sigma_n$ to balance the terms, which produces the two branches of $\beta$.

## Depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)

## Proof depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)

## Sources

- I. Steinwart and C. Scovel, *Fast rates for support vector machines using Gaussian kernels*, Annals of Statistics 35(2) (2007), Definitions 2.2–2.3 and Theorem 2.8. <https://doi.org/10.1214/009053606000001226>
