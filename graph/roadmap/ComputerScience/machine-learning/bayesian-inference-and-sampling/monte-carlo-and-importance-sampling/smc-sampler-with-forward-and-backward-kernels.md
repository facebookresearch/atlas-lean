# Sequential Monte Carlo sampler with forward and backward kernels

Let $E_0,\dots,E_T$ be finite sets ($T\ge1$), let $\gamma_t:E_t\to[0,\infty)$ have $Z_t=\sum_x\gamma_t(x)>0$, and put $\pi_t=\gamma_t/Z_t$. Let $K_t$ be Markov kernels from $E_{t-1}$ to $E_t$ (forward kernels) and $L_{t-1}$ Markov kernels from $E_t$ to $E_{t-1}$ (backward kernels), $t=1,\dots,T$, with the absolute-continuity condition

$$\gamma_t(x_t)\,L_{t-1}(x_t,x_{t-1})>0\ \Longrightarrow\ \gamma_{t-1}(x_{t-1})\,K_t(x_{t-1},x_t)>0 .$$

The incremental weight is

$$\tilde w_t(x_{t-1},x_t)=\frac{\gamma_t(x_t)\,L_{t-1}(x_t,x_{t-1})}{\gamma_{t-1}(x_{t-1})\,K_t(x_{t-1},x_t)}$$

where the denominator is positive, and $0$ otherwise. Fix a number of particles $N\ge1$. The sequential Monte Carlo sampler with multinomial resampling at every step generates the following random variables.

1. Draw $X_0^1,\dots,X_0^N$ independently from $\pi_0$ and set $\hat X_0^i=X_0^i$.
2. For $t=1,\dots,T$: given everything drawn so far, draw $X_t^1,\dots,X_t^N$ independently with $X_t^i\sim K_t(\hat X_{t-1}^i,\cdot)$, and set $w_t^i=\tilde w_t(\hat X_{t-1}^i,X_t^i)$. Then, if $t<T$, resample multinomially: given everything drawn so far, draw $\hat X_t^1,\dots,\hat X_t^N$ independently, each equal to $X_t^j$ with probability $W_t^j=w_t^j/\sum_kw_t^k$, for $j=1,\dots,N$ (with probability $1/N$ each if all $w_t^k=0$; this convention is not the sources', and it does not affect the estimates below, which are then $0$).

For $0\le t\le T$ the normalizing-constant estimate after $t$ steps is

$$\widehat Z_t=\prod_{s=1}^t\frac1N\sum_{i=1}^Nw_s^i ,$$

with $\widehat Z_0=1$.

**Initialization from another law.** Let $\eta_0$ be a probability distribution on $E_0$ with $\eta_0(x)>0$ whenever $\gamma_0(x)>0$. In the variant started from $\eta_0$, step 1 instead draws $X_0^1,\dots,X_0^N$ independently from $\eta_0$, gives them the initial weights $w_0^i=\gamma_0(X_0^i)/(Z_0\,\eta_0(X_0^i))$, and resamples them multinomially with these weights to obtain $\hat X_0^1,\dots,\hat X_0^N$, as in step 2; step 2 is unchanged, and the estimates carry the extra factor $\frac1N\sum_{i=1}^Nw_0^i$:

$$\widehat Z_t=\Bigl(\frac1N\sum_{i=1}^Nw_0^i\Bigr)\prod_{s=1}^t\frac1N\sum_{i=1}^Nw_s^i .$$

## Sources

- P. Del Moral, A. Doucet and A. Jasra, *Sequential Monte Carlo samplers*, J. R. Stat. Soc. B 68(3) (2006), 411–436, <https://doi.org/10.1111/j.1467-9868.2006.00553.x>; published version read from the authors' copy <https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf>, Sec. 3.1: the backward kernels, the extended targets $\tilde\gamma_n(x_{1:n})=\gamma_n(x_n)\prod_{k=1}^{n-1}L_k(x_{k+1},x_k)$, the weight recursion (11), the incremental weight (12), multinomial resampling, and Algorithm 3.1.1, with the threshold chosen so that it resamples at every iteration (the case of Sec. 3.2.1 and Sec. 3.4); Sec. 2.1, the initial importance weight (4), here with $\pi_0=\gamma_0/Z_0$ in place of the unnormalized target, which divides it by $Z_0$; Sec. 3.2.1, the estimate (14) of $Z_n/Z_{n-1}$ and the product of such estimates for $Z_n/Z_1$. The source indexes time from $1$.
- C. A. Naesseth, F. Lindsten and T. B. Schön, *Elements of sequential Monte Carlo*, Foundations and Trends in Machine Learning 12(3) (2019), 187–306, <https://doi.org/10.1561/2200000074>; read in arXiv:1903.04797v3, numbering of v3, Sec. 2.2: multinomial resampling, Algorithm 3 (sequential Monte Carlo with resampling at each iteration) and the normalization-constant estimate (2.18).
