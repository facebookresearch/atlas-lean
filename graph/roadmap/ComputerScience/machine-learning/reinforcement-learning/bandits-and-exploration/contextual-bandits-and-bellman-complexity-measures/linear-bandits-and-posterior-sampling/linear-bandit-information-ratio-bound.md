# The information ratio bound for linear bandits

**Theorem (Russo and Van Roy, Proposition 5).** In the finite Bayesian decision model, let $\mathcal A=\{a_1,\ldots,a_K\}\subset\mathbb R^d$, where $d\ge 1$ is an integer and $K=|\mathcal A|$. Let $\mathcal P$ be the family of joint outcome laws from which the prior draws $p^*$. Suppose that for every $p\in\mathcal P$ there exists $\theta_p\in\mathbb R^d$ such that

$$
\int R(y)\,dp_{a_i}(y)=\langle a_i,\theta_p\rangle\qquad(1\le i\le K),
$$

where $p_{a_i}$ is the marginal outcome law at action $a_i$. Under Thompson sampling, $\Gamma_t\le d/2$ almost surely for every integer $t\ge 1$. In particular, labeling an arbitrary $K$-armed problem by the $K$ standard basis vectors and taking its arm means as coordinates gives the bound $\Gamma_t\le K/2$ without any independence assumption on the arms.

## Proof

Fix a round and a posterior history. Write $\alpha_i=\mathbb P_t(A^*=a_i)$. Use the posterior mean shifts $\Delta_{a_i a_j}$ from the regret and information identities to form the real $K\times K$ matrix with entries $M_{ij}=\sqrt{\alpha_i\alpha_j}\,\Delta_{a_i a_j}$ for positive weights, and $M_{ij}=0$ whenever either weight vanishes. The regret identity gives $\delta_t=\operatorname{tr}M$. By the bounded-reward mean inequality (Fact 9), applied to both $R$ and $-R$, each relevant divergence is at least twice the squared mean shift. The information identity therefore gives $g_t\ge 2\|M\|_F^2$, where $\|M\|_F^2=\sum_{i,j=1}^K M_{ij}^2$.

For each model $p$, its vector of mean rewards belongs to the linear subspace

$$
V=\{(\langle a_i,x\rangle)_{i=1}^K:x\in\mathbb R^d\}\subset\mathbb R^K.
$$

The mean-reward vector is bounded, so its posterior mean, both before and after conditioning on a positive-probability event $A^*=a_j$, also belongs to $V$. Thus every column of $M$ lies in the image of $V$ under coordinatewise multiplication by $(\sqrt{\alpha_i})_{i=1}^K$. This proves $\operatorname{rank}M\le d$ without needing an integrability assumption on a choice of parameter vectors $\theta_p$.

For a real square matrix of rank $r$, the absolute trace is bounded by the sum of its $r$ nonzero singular values: in a singular value decomposition, the contribution of each singular value is multiplied by the inner product of two unit vectors. Cauchy–Schwarz then gives $|\operatorname{tr}M|^2\le r\|M\|_F^2$ (Fact 10), also valid for the zero matrix. Therefore $\delta_t^2\le d\|M\|_F^2\le (d/2)g_t$. If $g_t=0$, this forces $\delta_t=0$, so the ratio bound holds by convention as well.

## Depends on

- [Posterior information ratio](posterior-information-ratio.md)

## Proof depends on

- [Posterior regret and information identities for Thompson sampling](probability-matching-posterior-identities.md)

## Sources

- D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of Machine Learning Research 17(68), 2016, §6.2, Facts 9–10, pp. 15–16; §6.3, Proposition 3, p. 16; §6.5, Proposition 5, pp. 18–19. [Published paper](https://jmlr.org/papers/volume17/14-087/14-087.pdf)
