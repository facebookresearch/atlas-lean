# Growth-rate bound with delayed proliferation

This page concerns bet-hedging populations whose proliferation also depends on past population sizes, through point and distributed delays, while the environment switches as a Markov chain. It asks how a matrix test can bound their long-run expected growth rate.

**Setting.** The environment $\epsilon(t)$ is a continuous-time Markov chain on $\{1,\ldots,n\}$ with generator $\Pi = [\pi_{ij}]$. Individuals carry one of $n$ phenotypes. $x_k(t)$ is the number of individuals with phenotype $k$ at time $t$, and $x = (x_1,\ldots,x_n)^\top$. Phenotype $k$ grows at rate $g^k_i \ge 0$ in environment $i$ and switches to phenotype $\ell$ at rate $\omega^{k\ell}_i \ge 0$. With $G_i = \operatorname{diag}(g^1_i,\ldots,g^n_i)$, $\Omega_i = [\omega^{k\ell}_i]$ ($\omega^{kk}_i = -\sum_{\ell\ne k}\omega^{k\ell}_i$) and $A_i = G_i + \Omega_i^\top$, the delay-free **bet-hedging model** is $\dot x = A_{\epsilon(t)}x$. Its extension with delayed proliferation is

$$\Sigma_1:\ \dot x_k = g^k_{\epsilon(t)}x_k + \sum_\ell \omega^{\ell k}_{\epsilon(t)}x_\ell + p^k_{\epsilon(t)}x_k\big(t - d^k_{\epsilon(t)}\big) + \int_0^\infty q^k_{\epsilon(t)}(\tau)\,x_k(t-\tau)\,d\tau,$$

with delayed proliferation ($p^k_i \ge 0$ numbers, $d^k_i \ge 0$ point delays, $q^k_i \ge 0$ functions of finite support in $[0,\infty)$). Let $T$ be the least number such that $d^k_i \le T$ and $[0,T]$ contains the support of every $q^k_i$. The initial history is $x_k|_{[-T,0]} = \phi_k$, a continuous nonnegative function on $[-T,0]$ with $\lVert\phi_k\rVert = \sup_{t\in[-T,0]} \phi_k(t)$. The **growth rate** of $\Sigma_1$ is the infimum of $\lambda$ such that, for some $C > 0$, $\mathbb E\big[\sum_k x_k(t)\big] \le Ce^{\lambda t}\sum_k\lVert\phi_k\rVert$ for all $t \ge 0$, all initial histories $\phi$ and all initial environments.

**Notation.** $u_i$ is the $i$-th unit vector of $\mathbb R^n$, and $U_{ji} = u_ju_i^\top$. $I_n$ is the $n\times n$ identity matrix and $I$ is the $n^2\times n^2$ identity matrix. $\otimes$ is the Kronecker product. $\bigoplus_{i=1}^n A_i$ is the block-diagonal matrix with diagonal blocks $A_1,\ldots,A_n$. $e^{M}$ is the matrix exponential of a square matrix $M$. $\lVert v\rVert = \sum_k |v_k|$ for a vector $v$. A square matrix is Hurwitz if all its eigenvalues have negative real parts.

**Theorem.** Let $\bar A_0 = \Pi^\top\otimes I_n + \bigoplus_{i=1}^n A_i$. For $\lambda \in \mathbb R$, $i,j \in \{1,\ldots,n\}$ and $t \ge 0$, let $\bar A^{(\lambda)}_{ij} = u_i \otimes \big(p^j_i e^{-\lambda d^j_i}(U_{ji}e^{\Pi^\top d^j_i}) \otimes u_j^\top\big)$ and $\bar B^{(\lambda)}_{ij}(t) = u_i \otimes \big(q^j_i(t)e^{-\lambda t}(U_{ji}e^{\Pi^\top t}) \otimes u_j^\top\big)$. If

$$\bar T^{(\lambda)} = \bar A_0 - \lambda I + \sum_{i,j}\bar A^{(\lambda)}_{ij} + \sum_{i,j}\int_0^\infty \bar B^{(\lambda)}_{ij}(t)\,dt$$

is Hurwitz, then the growth rate of $\Sigma_1$ is less than $\lambda$; a bisection over $\lambda$ gives an upper bound.

## Expansion

Because all coefficients are nonnegative off the diagonal, the expected population vector conditioned on the current environment, obtained by stacking $\mathbb E[\mathbf 1\{\epsilon(t)=i\}\,x(t)]$ over $i$, satisfies a deterministic positive linear delay system (Proposition 3.6), and its norm equals $\mathbb E\lVert x(t)\rVert$ (Lemma 3.3). Exponential stability of positive delay systems is decided by a single Hurwitz test on the matrix obtained by summing all delayed coefficients (Proposition 1.1); shifting by $e^{-\lambda t}$ turns this into a growth-rate bound. The bisection is an immediate application: each $\lambda$ whose test matrix is Hurwitz is an upper bound, and the least such $\lambda$ can be located by bisection. The resulting bound lets one quantify how proliferation delays change the long-run growth of a bet-hedging strategy in a fluctuating environment.

The source measures initial histories by the integral norm $\int_{-T}^0\phi_k(t)\,dt$. With a point delay, that norm doesn't bound the value $\phi_k(0)$, so no single constant $C$ could serve for all histories. This page therefore uses the supremum norm, under which the source's argument goes through.

## Sources

- Masaki Ogura, Masashi Wakaiki and Victor M. Preciado, "Dynamic analysis of bet-hedging strategies as a protection mechanism against environmental fluctuations", arXiv:1603.04682 (2016), Theorem 3.1 and Remark 3.2, <https://doi.org/10.48550/arXiv.1603.04682>. Published version: 2016 IEEE 55th Conference on Decision and Control (CDC) (2016) 4178–4183, <https://doi.org/10.1109/CDC.2016.7798903>.
