# Recurrence–transience criterion for critical multitype Galton–Watson processes with immigration

This page concerns critical multitype Galton–Watson processes in which a random vector of immigrants joins the population at each generation. It asks when such a process is recurrent and when it is transient.

**Critical multitype Galton–Watson process with immigration.** Let $(Z_n)$ be a critical multitype Galton–Watson process with immigration with $d$ types. In each generation, each type-$i$ individual has an offspring vector $(X_{i,1},\dots,X_{i,d})$, where $X_{i,j}$ is its number of type-$j$ children. The offspring vectors are independent with laws depending only on the parent's type, and $P(X_{i,j} = 0) > 0$ for all $i, j$. The mean matrix $M = (E(X_{i,j}))_{i,j}$ is non-negative and primitive with Perron root $1$, with right and left eigenvectors $u$, $v$ normalized by $vu = u^\top u = 1$. At each generation an immigrant vector $A_n \in \mathbb N^d$ arrives. The $A_n$ are i.i.d. and independent of all offspring variables, with $P(A_1 = 0) > 0$, $E(A_1) = a$ and $\operatorname{Var}(A_1u) < \infty$. Assume $E(X_{i,j}^{2+\delta}) < \infty$ and $E((A_1u)^{2+\delta}) < \infty$ for some $\delta > 0$. Let $\Gamma_i = (\operatorname{Cov}(X_{i,j}, X_{i,j'}))_{j,j'}$ be the offspring covariance matrix of type $i$, and let $V(z) = \sum_{i=1}^d z_i \Gamma_i$. Recurrence and transience refer to the Markov chain $(Z_n)$.

**Proposition.** Let $(Z_n)$ be the critical multitype Galton–Watson process with immigration above. Then $(Z_n)$ is recurrent if $2au < u^\top V(v)u$ and transient if $2au > u^\top V(v)u$, recovering Kawazu's criterion.

## Depends on

- [Unlimited growth criterion for critical stochastic difference equations](unlimited-growth-criterion-for-critical-stochastic-difference-equations.md)

## Proof depends on

- [Unlimited growth criterion for critical stochastic difference equations](unlimited-growth-criterion-for-critical-stochastic-difference-equations.md)

## Expansion

For the immigration process the drift is the constant $a$, giving $c_1 = au$; there escape to infinity is transience.

## Sources

- E. Adam, *Criterion of unlimited growth for critical multidimensional stochastic models*, arXiv:1502.04046 (2015). <https://doi.org/10.48550/arXiv.1502.04046>. Published version: Advances in Applied Probability 48(4) (2016), 972–988, <https://doi.org/10.1017/apr.2016.61>. The result is Proposition 3.1 (Section 3.1) of the arXiv version.
