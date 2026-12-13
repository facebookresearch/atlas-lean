# Doubly stochastic renewal variance partition

Let $g$ be a probability density on $(0,\infty)$ with mean $1$, and let $M(t)$ be the number of events in $(0,t]$ of the [equilibrium renewal process](mean-count-of-an-equilibrium-renewal-process.md) with interval density $g$. Let $L\ge0$ be a random variable independent of $M$, fix a window length $T>0$, and put $N_T=M(LT)$, so that $N_T=0$ when $L=0$. Write $V_g(t)=\operatorname{Var}M(t)$ whenever $\mathbb E[M(t)^2]<\infty$. If $\mathbb E[N_T^2]<\infty$, then almost surely

$$\mathbb E[N_T\mid L]=LT,\qquad \operatorname{Var}(N_T\mid L)=V_g(LT),$$

and

$$\operatorname{Var}(N_T)=\operatorname{Var}(LT)+\mathbb E\bigl[V_g(LT)\bigr].$$

## Depends on

- [Mean count of an equilibrium renewal process](mean-count-of-an-equilibrium-renewal-process.md)

## Proof depends on

- [Mean count of an equilibrium renewal process](mean-count-of-an-equilibrium-renewal-process.md), for $\mathbb E\,M(t)=t$ at every $t\ge0$.

## Expansion

Because $L$ is independent of $M$, the conditional law of $N_T$ given $L=\ell$ is the law of $M(\ell T)$, by Fubini's theorem. With unit mean the mean page gives $\mathbb E\,M(t)=t$ for every $t\ge0$, so $\mathbb E[N_T\mid L]=LT$. Put $h(t)=\mathbb E[M(t)^2]$. Then $\mathbb E[N_T^2\mid L]=h(LT)$, and $\mathbb E\,h(LT)=\mathbb E[N_T^2]<\infty$, so $h(LT)$ is finite almost surely and $\operatorname{Var}(N_T\mid L)=h(LT)-(LT)^2=V_g(LT)$. By Jensen's inequality for conditional expectations, $\mathbb E[(LT)^2]\le\mathbb E[N_T^2]<\infty$. Since $T>0$, it follows that $\mathbb E[L^2]<\infty$ and $\operatorname{Var}(LT)$ is finite. Hence

$$\operatorname{Var}(N_T)=\mathbb E\bigl[\mathbb E(N_T^2\mid L)\bigr]-\bigl(\mathbb E\bigl[\mathbb E(N_T\mid L)\bigr]\bigr)^2=\mathbb E\bigl[V_g(LT)+(LT)^2\bigr]-\bigl(\mathbb E[LT]\bigr)^2,$$

which is $\operatorname{Var}(LT)+\mathbb E[V_g(LT)]$. On $\{L=0\}$, $N_T=0$, its conditional mean and variance are $0$, and $V_g(LT)=V_g(0)=0$; the unconditional $\operatorname{Var}(LT)$ need not vanish.

When $g$ is the exponential density, the equilibrium process is a Poisson process of rate $1$, so $V_g(t)=t$, and $N_T$ is mixed Poisson with mixing variable $LT$. The identity then reduces to the [variance decomposition of a mixed Poisson law](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/mixed-poisson/variance-poisson-mixture.md), $\operatorname{Var}(N_T)=\mathbb E[LT]+\operatorname{Var}(LT)$. That case covers exponential intervals only: a density with mean $1$ and variance $1$ need not be exponential, and then $M$ is not a Poisson process.

**Derived large-window form.** Suppose that $g$ has a finite third moment. Write $\phi$ for the variance of $g$, $\mu_{3,g}$ for its third central moment, $C_g=\tfrac16+\tfrac12\phi^2-\tfrac13\mu_{3,g}$, and $V_g(t)=\phi t+C_g+R_g(t)$. Since $V_g(0)=0$, $R_g(0)=-C_g$. Bounds on $R_g$ for a fixed law, such as those on the [asymptotic variance page](asymptotic-spike-count-variance-of-a-renewal-process.md), concern large arguments of $V_g$. Averaging them over $L$ needs control of $L$ near $0$: an atom of $L$ at $0$ can change the constant (it does unless $C_g=0$), and mass of $L$ near $0$ can slow the decay of the averaged remainder. The function $R_g$ is bounded on $[0,\infty)$. The count $M(t)$ has a finite second moment for each $t$, by step 1 of that page, and $\mathbb E[M(t)^2]$ is nondecreasing in $t$, so $V_g$ is bounded on bounded intervals; and $R_g(t)\to0$ as $t\to\infty$ by that page. Hence, for a fixed $L$ with $\mathbb E[L^2]<\infty$ (which makes $\mathbb E[N_T^2]$ finite for every $T$), dominated convergence gives $\operatorname{Var}(N_T)=\operatorname{Var}(LT)+\phi\,\mathbb E[N_T]+C_g\,\mathbb P(L>0)+o(1)$ as $T\to\infty$.

**Derived example.** Let $g$ be the gamma density with shape $2$ and mean $1$, so $\phi=\tfrac12$, $\mu_{3,g}=\tfrac12$ and $C_g=\tfrac18$. Let $P(t)$ count the points of a Poisson process of rate $2$, take $J$ uniform on $\{0,1\}$ and independent of it, and put $M(t)=\lfloor(P(t)+J)/2\rfloor$. Then $M$ counts every second point. After its first event, its intervals are independent gamma variables with shape $2$ and mean $1$, independent of the first waiting time, which has density $\tfrac12\cdot2e^{-2x}+\tfrac12\cdot4xe^{-2x}=e^{-2x}(1+2x)$, which is $1-G(x)$ for the distribution function $G$ of $g$. So $M$ is the equilibrium process. Write $2M(t)=P(t)+D$. Since $J$ is independent of the Poisson process, given $P(t)$, $D=0$ when $P(t)$ is even and $D=\pm1$ with probability $\tfrac12$ each when it is odd. Hence $\mathbb E\,M(t)=t$ and

$$V_g(t)=\tfrac14\bigl(2t+\mathbb P(P(t)\text{ odd})\bigr)=\frac t2+\frac{1-e^{-4t}}8,$$

so the identity reads $\operatorname{Var}(N_T)=\operatorname{Var}(LT)+\tfrac12\mathbb E[N_T]+\tfrac18-\tfrac18\mathbb E[e^{-4LT}]$.

- If $L=0$ or $L=2$ with probability $\tfrac12$ each, the additive correction $\tfrac18-\tfrac18\mathbb E[e^{-4LT}]$ tends to $\tfrac1{16}=C_g\,\mathbb P(L>0)$, not to $C_g$.
- If $L$ has density $1/(2\sqrt\ell)$ on $(0,1)$, the missing term $\tfrac18\mathbb E[e^{-4LT}]$ equals $\sqrt\pi\,\operatorname{erf}(2\sqrt T)/(32\sqrt T)>0$. So the signed residual $\operatorname{Var}(N_T)-\operatorname{Var}(LT)-\tfrac12\mathbb E[N_T]-\tfrac18$ is $-\sqrt\pi\,\operatorname{erf}(2\sqrt T)/(32\sqrt T)$, which is not $O(T^{-1})$.

For a gamma density with mean $1$ and shape $1/\phi$, $\mu_{3,g}=2\phi^2$, so $C_g=(1-\phi^2)/6$. This is the constant of the example ($\phi=\tfrac12$) and of the gamma partition in the source.

## Remarks

In the source model, events are generated by an equilibrium renewal process with interval density $g$ in operational time $t'$ and mapped to real time through $t'=\Lambda(t)=\int_0^t\lambda(s)\,ds$. If the rate equals $L$ throughout a bin of length $T$ starting at time $0$, the bin count is the number of operational-time events in $(0,LT]$, which is $N_T$. Counting in operational time uses no inverse of $\Lambda$, so $L=0$ is allowed.

The source describes $T>1/\mathbb E[\lambda]$ as a moderately large bin size. Its Eq. (4) gives an $O(T^{-1})$ error for the expected conditional variance, and Eqs. (5) and (11) use that approximation for the total variance. Both rate laws in the derived example satisfy the bin-size condition for all sufficiently large $T$. In the first, the atom at zero changes the limiting constant; in the second, the rate is positive almost surely but the residual is of order $T^{-1/2}$. The bin-size condition alone therefore does not guarantee the stated error after averaging over rates.

## Sources

- C. Aghamohammadi, C. Chandrasekaran and T. A. Engel, *A doubly stochastic renewal framework for partitioning spiking variability*, Nature Communications 16 (2025), 8656. <https://doi.org/10.1038/s41467-025-63821-4> (PMCID: PMC12484930) The time change is Eq. (1) of Results, and the law of total variance for a bin is Eq. (3). Eq. (4) approximates the expected conditional variance $\mathbb E[\operatorname{Var}(N_T\mid\lambda)]$ for moderately large bins by $\phi\,\mathbb E[N_T]+C_g$ with an $O(T^{-1})$ error. Eqs. (5) and (11) display the total variance, including $\operatorname{Var}(\lambda T)$, with that approximation. They are not used in the statement above. The article treats the rate as approximately constant within a bin; the identity here assumes that it is exactly constant. In the [Supplementary Information](https://static-content.springer.com/esm/art%3A10.1038%2Fs41467-025-63821-4/MediaObjects/41467_2025_63821_MOESM1_ESM.pdf), Supplementary Note 1.1, Theorem 2 and Corollary 1 (p. 5) give $\mathbb E[N_T\mid\lambda]=\lambda T$, and Theorem 4 (pp. 5–6) states the averaged expansion.
