# Finite-variance weak convergence of centred QSOs

This page models a population in which an offspring's trait is the mean of its two parents' traits plus an independent random perturbation. The model iterates a centred quadratic stochastic operator on $\mathbb{R}^d$. The page asks whether the iterated trait distributions settle down weakly when the perturbation has finite variance, and if so, to what limit.

A **quadratic stochastic operator** on finite signed measures is a symmetric bilinear map $\mathbf{Q}$ with $\|\mathbf{Q}(F_1,F_2)\|_{TV} = \|F_1\|_{TV}\|F_2\|_{TV}$, where $\|\cdot\|_{TV}$ is the total variation norm, that maps pairs of non-negative measures to non-negative measures. Its iterates on probability measures are $\mathbb{Q}^0(F) = F$ and $\mathbb{Q}^{n+1}(F) = \mathbf{Q}(\mathbb{Q}^n(F), \mathbb{Q}^n(F))$. For a probability measure $G$ on $\mathbb{R}^d$ the **centred** quadratic stochastic operator is

$$\mathbf{Q}_G(F_1,F_2) = \dot F_1 * \dot F_2 * G, \qquad \dot F(A) := F(2A),$$

where $2A = \{2x : x \in A\}$ and $(F_1 * F_2)(A) = \int_{\mathbb{R}^d} F_1(A - y)\,dF_2(y)$ is convolution. In other words, the offspring trait is $\tfrac12(X + X') + Y$ with independent parental traits $X \sim F_1$, $X' \sim F_2$ and perturbation $Y \sim G$. Write $\mathbb{Q}_G^n$ for the iterates of $\mathbf{Q}_G$, and write $H^{(n)} = \mathbb{Q}_G^n(F)$ for a probability measure $F$ on $\mathbb{R}^d$.

The characteristic function of a probability measure $H$ on $\mathbb{R}^d$ is $\varphi_H(s) = \int_{\mathbb{R}^d} e^{i s\cdot x}\,dH(x)$ for $s \in \mathbb{R}^d$, where $s\cdot x$ is the scalar product. The mean of $F$ is $m = \int_{\mathbb{R}^d} x\,dF(x)$. The measure $G$ has finite first and second moments when $\int |x|\,dG(x)$ and all $\int x_j x_k\,dG(x)$ are finite, and it has mean $0$ when $\int x\,dG(x) = 0$. Probability measures $H^{(n)}$ converge weakly to $H^{(\infty)}$ when $\int f\,dH^{(n)} \to \int f\,dH^{(\infty)}$ for every bounded continuous function $f$.

**Theorem.** Let $F$ have finite mean $m \in \mathbb{R}^d$ and $G$ finite first and second moments with mean $0$. Then $H^{(n)}$ converges weakly to a probability measure $H^{(\infty)}$ with characteristic function

$$\varphi_{H^{(\infty)}}(s) = e^{i m\cdot s}\lim_{n\to\infty}\prod_{j=0}^{n-1}\Big(\varphi_G\big(s/2^j\big)\Big)^{2^j}, \qquad s \in \mathbb{R}^d.$$

## Depends on

None.

## Proof depends on

- [Lévy's continuity theorem](../../../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Expansion

The characteristic function of $\mathbf{Q}_G(F,F)$ is $\varphi_F(s/2)^2\varphi_G(s)$, and iterating gives $\varphi_{H^{(n)}}(s) = \varphi_F(s/2^n)^{2^n}\prod_{j=0}^{n-1}\varphi_G(s/2^j)^{2^j}$. Thus $H^{(n)}$ is the law of $X^{(n)} + Y^{(n)}$ with $X^{(n)} = 2^{-n}(X_1 + \dots + X_{2^n})$, a sample mean of $2^n$ founder traits, and $Y^{(n)} = \sum_{j=0}^{n-1} 2^{-j}(Y_{j,1} + \dots + Y_{j,2^j})$, a weighted sum of independent perturbations. By the law of large numbers $X^{(n)} \to m$, while $\operatorname{Var}(Y^{(n)}) = \sum_j 2^{-j}\operatorname{Var}(Y) < \infty$, giving convergence of $Y^{(n)}$. The same representation yields an exact simulation algorithm for $H^{(n)}$.

## Sources

- Krzysztof Bartoszek, Joachim Domsta and Małgorzata Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci. Soc. 42(4) (2019), 1813–1830. <https://doi.org/10.1007/s40840-017-0575-8> Theorem 4.1. Locators use the numbering of the preprint, titled *Centred quadratic stochastic operators*, arXiv:1511.07506.
