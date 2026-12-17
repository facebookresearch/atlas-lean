# Covariance of the nonlinear Gaussian target on the sphere

For each positive integer $d$, put $S_d=\{x\in\mathbb R^d:\|x\|_2=\sqrt d\}$. The nonlinear target component $f_d^{\mathrm{NL}}$ is a real process on $S_d$ whose finite collections of evaluations are jointly centered Gaussian. Its covariance has a profile $\Sigma_d:[-1,1]\to\mathbb R$ such that

$$
\mathbb E[f_d^{\mathrm{NL}}(x)f_d^{\mathrm{NL}}(x')]=\Sigma_d(\langle x,x'\rangle/d)\qquad(x,x'\in S_d).
$$

For $U$ uniform on $S_d$ with first coordinate $U_1$, require $\mathbb E[\Sigma_d(U_1/\sqrt d)]=0$ and $\mathbb E[U_1\Sigma_d(U_1/\sqrt d)]=0$. The pointwise variance $\Sigma_d(1)$ tends to a finite $F_*^2\ge 0$ as $d\to\infty$. The same realization of the process supplies the nonlinear component at every training input.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Mei and A. Montanari, The generalization error of random features regression: precise asymptotics and the double descent curve, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, DOI 10.1002/cpa.22008, arXiv:1908.05355v5, Section 5, Assumption 3, Equations (11)–(12), and Remark 3.
