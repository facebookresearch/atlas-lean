# Mean generation interval contracts under competing infectious contacts

**General stochastic SIR model.** Each person $i$ in a finite population is infected at time $t_i$ ($t_i=\infty$ if never) and stops being infectious at $t_i+r_i$, with a finite random recovery period $r_i$. Once infected, $i$ makes infectious contact with person $j$ after an **infectious contact interval** $\tau_{ij}$, a positive random variable with conditional cdf $F_{ij}(\tau\mid r_i)$ that may put mass at $\infty$ (no contact); $F_{ij}(\tau\mid r_i)=F_{ij}(\infty\mid r_i)$ for $\tau\ge r_i$. If $j$ is still susceptible at the contact time $t_{ij}=t_i+\tau_{ij}$, then $i$ infects $j$, $t_j=t_{ij}$, and we write $v_j=i$ (the infector of $j$). Imported infections arrive at importation times $t_{0j}$. The **generation interval** of the pair is $t_j-t_i=\tau_{ij}$ on the event $v_j=i$.

**Lemma (Lemma 1).**

$$
\mathbb E\bigl[\tau_{ij}\bigm| v_j=i\bigr]\le\mathbb E\bigl[\tau_{ij}\bigm|\tau_{ij}<\infty\bigr].
$$

Let $S_{*j}(t_i+\tau)$ be the probability that $j$ escapes infectious contact from all sources other than $i$ during $(t_i,t_i+\tau)$. Equality holds when $\tau_{ij}$ is almost surely constant given $\tau_{ij}<\infty$, and when $j$ is not at risk of infectious contact from any source other than $i$ (then $S_{*j}\equiv1$). The source adds that the contraction is largest when $S_{*j}$ decreases fastest, that is, when the risk to $j$ from other sources is greatest.

**Remark (the source's equality condition).** The source also states that equality holds if and only if, for almost every $r_i$, $\tau_{ij}$ or $S_{*j}(t_i+\tau_{ij})$ is constant given $r_i$ and $\tau_{ij}<\infty$. The "if" direction fails for the unconditional means of the Lemma. Let $r_i\in\{1,10\}$ with probability $1/2$ each, let $\tau_{ij}$ be uniform on $(0,1)$ given $r_i=1$ and uniform on $(5,6)$ given $r_i=10$, and let $S_{*j}(t_i+\tau)=1$ for $\tau\in[0,1]$ and $S_{*j}(t_i+\tau)=1/2$ for $\tau\in[5,6]$. Then $S_{*j}(t_i+\tau_{ij})$ is constant given $r_i$, yet $\mathbb E[\tau_{ij}\mid v_j=i]=(0.5\cdot1\cdot0.5+5.5\cdot0.5\cdot0.5)/(1\cdot0.5+0.5\cdot0.5)=13/6<3=\mathbb E[\tau_{ij}\mid\tau_{ij}<\infty]$, because conditioning on $v_j=i$ changes the law of $r_i$.

**Consequence.** As an epidemic grows, the mean observed generation interval contracts relative to the intrinsic infectious-contact-interval distribution (**global competition**, driven by overall prevalence); with rapid transmission within clusters of contacts it can contract even when the global prevalence is low (**local competition**, driven by prevalence within households or clusters). The source notes that the effect of this contraction on estimates from models that assume a constant generation or serial interval distribution is difficult to assess, and that such an assumption may be reasonable in the early stages of an epidemic with little clustering of contacts, in an epidemic with $R_0$ near one, or in an endemic situation.

## Expansion

Condition on $r_i$ and $\tau_{ij}<\infty$, and let $F^*_{ij}=F_{ij}/F_{ij}(\infty\mid r_i)$. Then $v_j=i$ exactly when $j$ escapes contact from all other sources during $(t_i,t_i+\tau_{ij})$; call that escape probability $S_{*j}(t_i+\tau)$. The law of $\tau_{ij}$ given $v_j=i$ has density proportional to $S_{*j}(t_i+\tau)\,dF^*_{ij}(\tau\mid r_i)$, so

$$
\mathbb E[\tau_{ij}\mid r_i,v_j=i]-\mathbb E[\tau_{ij}\mid r_i,\tau_{ij}<\infty]=\operatorname{Cov}\Bigl(\tau_{ij},\ \tfrac{S_{*j}(t_i+\tau_{ij})}{\psi}\Bigm| r_i,\tau_{ij}<\infty\Bigr)\le0,
$$

where $\psi$ normalizes, because $S_{*j}$ is nonincreasing in $\tau$ (Chebyshev's covariance inequality for a function and a monotone decreasing transform of the same variable). This is the source's inequality (2) given $r_i$; the covariance vanishes only if one of the two variables is constant given $r_i$. The source then averages over $r_i$ by iterated expectation, its (3). Since the source's $S_{*j}(t_i+\tau)$ does not depend on $r_i$, the same computation conditioned only on $\tau_{ij}<\infty$, with $dF^*_{ij}(\tau\mid r_i)$ replaced by the law of $\tau_{ij}$ given $\tau_{ij}<\infty$, gives the lemma directly. Equality given almost every $r_i$ does not give equality in the lemma, because conditioning on $v_j=i$ changes the law of $r_i$ (see the Remark).

Statement prerequisites:

- [Reproductive number from growth rate and generation interval](../euler-lotka-equation-and-the-reproduction-number/reproduction-number.md)

## Sources

- E. Kenah, M. Lipsitch and J. M. Robins, "Generation interval contraction and epidemic data analysis", arXiv:0706.2024 (2007), Section 2 (general stochastic SIR model) and Section 3 (Lemma 1, Eqs. for $\mathbb E[\tau_{ij}\mid r_i,\tau_{ij}<\infty]$ and the equality conditions), <https://doi.org/10.48550/arXiv.0706.2024>.
