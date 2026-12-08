# Bounded cohomology of a discrete group

The $n$-th bounded cohomology $H^n_b(\Gamma, V)$ of a discrete group $\Gamma$ with coefficients in a normed $\mathbb{R}[\Gamma]$-module $V$ is the $n$-th cohomology of $C^\bullet_b(\Gamma, V)^\Gamma$, endowed with the quotient $\ell^\infty$-seminorm.

**Definition.** Let $\Gamma$ be a discrete group and let $V$ be a normed $\mathbb{R}[\Gamma]$-module. For each integer $n \ge 0$, the **$n$-th bounded cohomology** of $\Gamma$ with coefficients in $V$ is the real vector space

$$
H^n_b(\Gamma, V) = \frac{\ker\bigl(\delta^n \colon C^n_b(\Gamma, V)^\Gamma \to C^{n+1}_b(\Gamma, V)^\Gamma\bigr)}{\mathrm{im}\bigl(\delta^{n-1} \colon C^{n-1}_b(\Gamma, V)^\Gamma \to C^n_b(\Gamma, V)^\Gamma\bigr)},
$$

where by convention $C^{-1}_b(\Gamma, V)^\Gamma = \{0\}$ and $\delta^{-1} = 0$. It is equipped with the **canonical quotient seminorm**

$$
\|\alpha\|_\infty = \inf\bigl\{\|c\|_\infty \mid c \in Z^n_b(\Gamma, V)^\Gamma,\; [c] = \alpha\bigr\} \qquad (\alpha \in H^n_b(\Gamma, V)).
$$

When $V = \mathbb{R}$ carries the trivial $\Gamma$-action and standard absolute value, one writes $H^n_b(\Gamma, \mathbb{R})$. Any group homomorphism $\varphi \colon \Gamma_1 \to \Gamma_2$ and normed $\mathbb{R}[\Gamma_2]$-module $V$ (regarded as a $\Gamma_1$-module via $\varphi$) define the pullback cochain map $(\varphi^* f)(g_0, \dots, g_n) = f(\varphi(g_0), \dots, \varphi(g_n))$ on $C^\bullet_b$, inducing $\varphi^* \colon H^n_b(\Gamma_2, V) \to H^n_b(\Gamma_1, V)$.

## Depends on

- [Homogeneous bounded bar cochain complex](homogeneous-bounded-bar-complex.md)

## Proof depends on

None.

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 1, Definitions 1.1–1.2 and Section 1.5.
