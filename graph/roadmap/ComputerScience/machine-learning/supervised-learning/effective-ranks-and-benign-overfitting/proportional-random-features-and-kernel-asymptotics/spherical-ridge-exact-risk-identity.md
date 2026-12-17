# Exact prediction-risk identity for spherical random-features ridge regression

Let $d,n,N$ be positive integers and $S_d=\{x\in\mathbb R^d:\|x\|_2=\sqrt d\}$. Fix training covariates $X=(x_j)_{j=1}^n$ and feature directions $\Theta=(\theta_a)_{a=1}^N$ in $S_d$. Let $f_d:S_d\to\mathbb R$ be a square-integrable target under the uniform probability law on $S_d$, let $\sigma:\mathbb R\to\mathbb R$, and put $\phi_a(x)=\sigma(\langle\theta_a,x\rangle/\sqrt d)$ for $1\le a\le N$. Assume these features are square-integrable under the same law and write $\phi(x)=(\phi_1(x),\ldots,\phi_N(x))^\top\in\mathbb R^N$. For realized training noise $\varepsilon=(\varepsilon_j)_{j=1}^n\in\mathbb R^n$, set $y=(y_j)_{j=1}^n\in\mathbb R^n$ with $y_j=f_d(x_j)+\varepsilon_j$.

For coefficients $a\in\mathbb R^N$, the predictor is $x\mapsto\langle a,\phi(x)\rangle$, with no additional intercept or scaling. For $\lambda>0$, its fitted coefficient vector is the unique minimizer

$$
\widehat a(\lambda)=\operatorname*{arg\,min}_{a\in\mathbb R^N}\left\{\frac{1}{n}\sum_{j=1}^n\bigl(y_j-\langle a,\phi(x_j)\rangle\bigr)^2+\frac{N\lambda}{d}\|a\|_2^2\right\}.
$$

Let $\mathbb E_x$ average only over a fresh uniform $x\in S_d$, with the target and training quantities fixed. The prediction risk is

$$
R_{\mathrm{RF}}(f_d,X,\Theta,\lambda;\varepsilon)=\mathbb E_x\bigl[(f_d(x)-\langle\widehat a(\lambda),\phi(x)\rangle)^2\bigr].
$$

Define $Z\in\mathbb R^{n\times N}$, $V\in\mathbb R^N$, and $U\in\mathbb R^{N\times N}$ by $Z_{ja}=\phi_a(x_j)/\sqrt d$, $V_a=\mathbb E_x[f_d(x)\phi_a(x)]$, and $U_{ab}=\mathbb E_x[\phi_a(x)\phi_b(x)]$ for $1\le j\le n$ and $1\le a,b\le N$. With $I_N$ the $N\times N$ identity and $\Xi=(Z^\top Z+\lambda(N/d)(n/d)I_N)^{-1}\in\mathbb R^{N\times N}$, the risk satisfies

$$
R_{\mathrm{RF}}(f_d,X,\Theta,\lambda;\varepsilon)=\mathbb E_x[f_d(x)^2]-\frac{2}{\sqrt d}y^\top Z\Xi V+\frac{1}{d}y^\top Z\Xi U\Xi Z^\top y.
$$

## Depends on

- [Random-features ridge regression model in the proportional regime](random-features-ridge-model.md)

## Proof depends on

None.

## Sources

- S. Mei and A. Montanari, The generalization error of random features regression: precise asymptotics and the double descent curve, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, DOI 10.1002/cpa.22008, arXiv:1908.05355v5, Section 1, Equations (1)–(3), and Section 8, Equations (54)–(56).
