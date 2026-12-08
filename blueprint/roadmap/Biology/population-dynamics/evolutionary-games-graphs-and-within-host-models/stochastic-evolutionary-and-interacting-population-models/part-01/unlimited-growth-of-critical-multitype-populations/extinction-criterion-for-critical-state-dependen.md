# Extinction criterion for critical state-dependent multitype Galton–Watson processes

This page concerns multitype Galton–Watson populations whose offspring laws depend on the current population state, with a critical base mean matrix plus a non-negative correction. It asks when such a population dies out almost surely and when it survives with positive probability.

**State-dependent multitype Galton–Watson process.** Let $Z_n \in \mathbb N^d$ count individuals of $d$ types. Given $Z_n = z$, each type-$i$ individual independently produces an offspring vector $(X_{i,1}(z),\dots,X_{i,d}(z))$ whose law depends only on $i$ and the current state $z$. Here $X_{i,j}(z)$ is the number of type-$j$ offspring. Assume the mean matrix $M(z) = (E(X_{i,j}(z)))_{i,j}$ is $M(z) = M + C(z)$ with $M$ non-negative primitive with Perron root $1$ (right and left eigenvectors $u$, $v$, $vu = u^\top u = 1$) and $C(z) \ge 0$. Assume that $g(z) = zC(z) \to D \in \mathbb R_+^d$ as $\|z\| \to \infty$, where $\|\cdot\|$ is the Euclidean norm. Assume that the offspring covariance matrices $\Gamma_i(z) = (\operatorname{Cov}(X_{i,j}(z), X_{i,j'}(z)))_{j,j'}$ converge to $\Gamma_i$. Assume that $E(X_{i,j}(z)^{2+\delta}) < K$ uniformly in $i$, $j$, $z$ for some $\delta > 0$ and $K > 0$. Finally, assume that $0$ is absorbing and all other states communicate. Let $V(z) = \sum_{i=1}^d z_i \Gamma_i$. The process becomes extinct when $Z_n$ reaches $0$.

**Theorem.** If $\dfrac{2Du}{u^\top V(v) u} < 1$, the process becomes extinct almost surely. If $\dfrac{2Du}{u^\top V(v) u} > 1$, the process survives with positive probability.

## Depends on

- [Unlimited growth criterion for critical stochastic difference equations](unlimited-growth-criterion-for-critical-stochastic-difference-equations.md)

## Proof depends on

- [Unlimited growth criterion for critical stochastic difference equations](unlimited-growth-criterion-for-critical-stochastic-difference-equations.md)

## Expansion

Writing $Z_{n+1} = Z_n M + g(Z_n) + \xi_n$ with $\xi_n$ the centered offspring sum puts the process in the setting of the unlimited growth criterion with $\alpha = 0$. The drift along $u$ is $g(Z_n)u \to Du$, so $c_1 = Du$. Also $E((\xi_n u)^2 \mid \mathcal F_n) = (Z_n u)\, u^\top V(v) u + (\text{transverse and lower-order terms})$, so $d_1 = u^\top V(v)u$. The condition $c_1 \gtrless d_1/2$ becomes $2Du \gtrless u^\top V(v)u$. Since $0$ is absorbing and other states communicate, "does not tend to infinity" means extinction.

## Sources

- E. Adam, *Criterion of unlimited growth for critical multidimensional stochastic models*, arXiv:1502.04046 (2015). <https://doi.org/10.48550/arXiv.1502.04046>. Published version: Advances in Applied Probability 48(4) (2016), 972–988, <https://doi.org/10.1017/apr.2016.61>. The result is Theorem 3.1 (Section 3.2) of the arXiv version.
