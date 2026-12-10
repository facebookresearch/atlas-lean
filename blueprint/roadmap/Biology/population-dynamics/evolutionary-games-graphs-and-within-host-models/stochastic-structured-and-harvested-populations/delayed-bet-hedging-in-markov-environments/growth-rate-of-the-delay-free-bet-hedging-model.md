# Growth rate of the delay-free bet-hedging model

This page concerns a population of phenotypes that grow and switch among themselves, with no delays, in an environment that fluctuates as a continuous-time Markov chain. It asks for an exact formula for the population's long-run expected growth rate.

**Setting.** The environment $\epsilon(t)$ is a continuous-time Markov chain on $\{1,\ldots,n\}$ with generator $\Pi = [\pi_{ij}]$. Individuals carry one of $n$ phenotypes. $x_k(t)$ is the number of individuals with phenotype $k$ at time $t$, and $x = (x_1,\ldots,x_n)^\top$. Phenotype $k$ grows at rate $g^k_i \ge 0$ in environment $i$ and switches to phenotype $\ell$ at rate $\omega^{k\ell}_i \ge 0$. With $G_i = \operatorname{diag}(g^1_i,\ldots,g^n_i)$, $\Omega_i = [\omega^{k\ell}_i]$ ($\omega^{kk}_i = -\sum_{\ell\ne k}\omega^{k\ell}_i$) and $A_i = G_i + \Omega_i^\top$, the delay-free **bet-hedging model** is $\dot x = A_{\epsilon(t)}x$. Its **growth rate** is the infimum of $\lambda$ such that, for some $C > 0$, $\mathbb E\big[\sum_k x_k(t)\big] \le Ce^{\lambda t}\sum_k \phi_k$ for all $t \ge 0$, all nonnegative initial states $x(0) = \phi$ and all initial environments.

**Notation.** $I_n$ is the $n\times n$ identity matrix and $I$ is the $n^2\times n^2$ identity matrix. $\otimes$ is the Kronecker product. $\bigoplus_i A_i$ is the block-diagonal matrix with diagonal blocks $A_1,\ldots,A_n$. A square matrix is Hurwitz if all its eigenvalues have negative real parts, and Metzler if its off-diagonal entries are nonnegative.

**Theorem.** Let $\bar A_0 = \Pi^\top\otimes I_n + \bigoplus_{i=1}^n A_i$. If $\bar A_0 - \lambda I$ is Hurwitz, then the growth rate of $\dot x = A_{\epsilon(t)}x$ is less than $\lambda$. Without delays the condition is also necessary, so the growth rate of $\dot x = A_{\epsilon(t)}x$ is the largest real eigenvalue of the Metzler matrix $\Pi^\top \otimes I_n + \bigoplus_i A_i$.

## Expansion

The resulting formula lets one compare bet-hedging strategies (phenotype switching rates) by their long-run growth in a fluctuating environment.

## Sources

- Masaki Ogura, Masashi Wakaiki and Victor M. Preciado, "Dynamic analysis of bet-hedging strategies as a protection mechanism against environmental fluctuations", arXiv:1603.04682 (2016), Remark 3.2, <https://doi.org/10.48550/arXiv.1603.04682>. Published version: 2016 IEEE 55th Conference on Decision and Control (CDC) (2016) 4178–4183, <https://doi.org/10.1109/CDC.2016.7798903>.
