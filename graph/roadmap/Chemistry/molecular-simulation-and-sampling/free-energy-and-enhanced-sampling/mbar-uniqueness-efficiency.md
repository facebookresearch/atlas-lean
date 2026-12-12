# Uniqueness, Consistency and Asymptotic Efficiency of MBAR

The multistate Bennett acceptance ratio equations for samples from several thermodynamic states always have a solution unique up to a common additive constant; it is the nonparametric maximum-likelihood estimate of the biased-sampling model and is consistent, asymptotically normal and efficient.

Let $(X,m)$ be a measure space and $K\ge 2$. For $k=1,\dots,K$ let $u_k:X\to\mathbb{R}$ be measurable reduced potentials with $c_k=\int_X e^{-u_k}\,dm\in(0,\infty)$, and set $f_k=-\log c_k$ and $p_k=e^{f_k-u_k}$. For each $k$ draw $N_k\ge 1$ i.i.d. samples from $p_k$, independently across $k$, and pool them as $x_1,\dots,x_N$ with $N=\sum_k N_k$. The MBAR equations for $\hat f\in\mathbb{R}^K$ are

$$
\hat f_i=-\log\sum_{n=1}^{N}\frac{e^{-u_i(x_n)}}{\sum_{k=1}^{K}N_k\,e^{\hat f_k-u_k(x_n)}},\qquad i=1,\dots,K.
$$

(a) Existence and uniqueness. The function $\ell(\varphi)=\sum_{n=1}^N\log\sum_{k=1}^K N_k e^{\varphi_k-u_k(x_n)}-\sum_{k=1}^K N_k\varphi_k$ on $\mathbb{R}^K$ is convex, satisfies $\ell(\varphi+t\mathbf{1})=\ell(\varphi)$ for $t\in\mathbb{R}$ and $\mathbf 1=(1,\dots,1)$, and is strictly convex and coercive on the hyperplane $\{\sum_k\varphi_k=0\}$; its critical points are exactly the solutions of the MBAR equations. Hence for every realization of the samples the MBAR equations have a solution, and two solutions differ by a multiple of $\mathbf 1$.

(b) Consistency and asymptotic normality. Let $N\to\infty$ with $N_k/N\to a_k\in(0,1)$ for all $k$. Then $\hat f_i-\hat f_j\to f_i-f_j$ almost surely for all $i,j$, and $\sqrt N\big((\hat f_i-\hat f_j)-(f_i-f_j)\big)_{i,j}$ converges in distribution to a centered Gaussian vector. Its covariance is given by the Shirts-Chodera formula: with $W_{nk}=e^{f_k-u_k(x_n)}/\sum_j N_j e^{f_j-u_j(x_n)}$, $\Lambda=\operatorname{diag}(N_1,\dots,N_K)$ and the Moore-Penrose pseudoinverse,

$$
\Theta=W^{\top}\big(I_N-W\Lambda W^{\top}\big)^{+}W,\qquad \operatorname{Var}(\hat f_i-\hat f_j)\approx\Theta_{ii}+\Theta_{jj}-2\Theta_{ij},
$$

and the plug-in version with $\hat f$ in place of $f$ estimates it.

(c) Efficiency. $\hat f$ is the nonparametric maximum-likelihood estimator of the log normalizing constants in the Vardi biased-sampling model in which the reference measure is treated as unknown and the weight functions $e^{-u_k}$ are known; by Gill, Vardi and Wellner it is asymptotically efficient in that model, and among the extended bridge-sampling estimators considered by Shirts and Chodera it has the smallest asymptotic variance.

## Context

MBAR is the standard estimator for combining simulations at many thermodynamic states into free energies and reweighted averages; this result guarantees that its equations are well posed and that no other estimator in the biased-sampling model is asymptotically more precise.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiating gives $\partial_i\ell=N_ie^{\varphi_i}\sum_n e^{-u_i(x_n)}/D_n-N_i$ with $D_n=\sum_kN_ke^{\varphi_k-u_k(x_n)}$, which vanishes exactly under the MBAR equations since $N_i\ge1$. The Hessian is a sum over $n$ of covariance matrices of strictly positive probability vectors on $\{1,\dots,K\}$, whose common kernel is spanned by $\mathbf 1$; coercivity follows because the asymptotic slope $N\max_kv_k-\sum_kN_kv_k$ is positive for every nonconstant direction $v$. Consistency follows from the strong law for the normalized objective, whose unique minimizer modulo constants is $f$, together with argmin consistency for convex random functions; normality follows by a Taylor expansion of the score with bounded weight ratios $e^{-u_i}/\sum_ja_je^{f_j-u_j}\le e^{-f_i}/a_i$, and efficiency from the Gill-Vardi-Wellner theory. The prerequisites are convex analysis on quotients by constants, the convexity lemma for argmin consistency, the multivariate central limit theorem, and pseudoinverse calculus.

## Sources

- M. R. Shirts, J. D. Chodera, Statistically optimal analysis of samples from multiple equilibrium states, J. Chem. Phys. 129 (2008) 124105. [doi:10.1063/1.2978177](https://doi.org/10.1063/1.2978177)
- R. D. Gill, Y. Vardi, J. A. Wellner, Large sample theory of empirical distributions in biased sampling models, Ann. Statist. 16 (1988) 1069-1112. [doi:10.1214/aos/1176350948](https://doi.org/10.1214/aos/1176350948)
