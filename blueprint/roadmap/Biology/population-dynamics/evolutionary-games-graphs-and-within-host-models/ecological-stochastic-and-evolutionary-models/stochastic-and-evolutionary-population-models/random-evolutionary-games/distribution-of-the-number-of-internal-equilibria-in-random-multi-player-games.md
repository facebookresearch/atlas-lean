# Distribution of the number of internal equilibria in random multi-player games

**Setting.** In a $d$-player two-strategy evolutionary game, a focal player using strategy $A$ (resp. $B$) facing $k$ co-players of type $A$ among the other $d - 1$ receives payoff $a_k$ (resp. $b_k$). Under the replicator dynamics for the frequency $x \in (0,1)$ of $A$, the internal equilibria correspond, via $y = x/(1-x) \in (0, \infty)$, to the positive roots of

$$P(y) = \sum_{k=0}^{d-1} \beta_k \binom{d-1}{k} y^k, \qquad \beta_k = a_k - b_k.$$

In a *random* game the payoffs are random; item 1 treats three laws of the $\beta_k$ (Gaussian, uniform, and differences of uniforms), and items 3 and 4 treat i.i.d. symmetric and sign-biased $\beta_k$. Let $p_m$ be the probability of exactly $m$ internal equilibria, $0 \le m \le d-1$.

**Theorem.**

1. *(Exact distribution.)* Let $n = d-1$, $\delta_i = \binom{d-1}{i}$, and let $p_{m,2k,n-m-2k}$ be the probability that $P$ has $m$ positive, $2k$ non-real and $n-m-2k$ negative roots, so that $p_m = \sum_{k=0}^{\lfloor (n-m)/2 \rfloor} p_{m,2k,n-m-2k}$. For $x_1,\dots,x_{n-2k} \in \mathbb{R}$, $r_1,\dots,r_k > 0$ and $\alpha_1,\dots,\alpha_k \in (0,\pi)$ let $z = (x_1,\dots,x_{n-2k}, r_1e^{i\alpha_1}, r_1e^{-i\alpha_1},\dots,r_ke^{i\alpha_k}, r_ke^{-i\alpha_k})$, let $\sigma_j = \sigma_j(z)$ be its elementary symmetric polynomials ($\sigma_0 = 1$), and let $\Delta = \prod_{i<j}|z_i - z_j|$. Write $c_{m,k} = 2^k/(m!\,k!\,(n-m-2k)!)$ and

    $$\int_{m,k} F = \int_{(0,\infty)^m}\int_{(-\infty,0)^{n-m-2k}}\int_{(0,\infty)^k}\int_{(0,\pi)^k} F\; r_1\cdots r_k\,\Delta\; d\alpha\, dr\, dx_{m+1}\cdots dx_{n-2k}\, dx_1\cdots dx_m,$$

    - *(General law, Zaporozhets.)* If the coefficients of a random polynomial $\xi_0t^n + \xi_1t^{n-1} + \dots + \xi_n$ have a joint density $\rho$, it has $m$ positive, $2k$ non-real and $n-m-2k$ negative roots with probability

        $$c_{m,k}\int_{m,k}\int_{\mathbb{R}}\rho\big(a\sigma_0, -a\sigma_1, \dots, (-1)^n a\sigma_n\big)\,|a|^n\,da.$$

    - *(Gaussian.)* If the $\beta_k$ are i.i.d. standard normal,

        $$p_{m,2k,n-m-2k} = c_{m,k}\,\frac{\Gamma(d/2)}{\pi^{d/2}\prod_{i=0}^{n}\delta_i}\int_{m,k}\Big(\sum_{i=0}^{n}\frac{\sigma_i^2}{\delta_i^2}\Big)^{-d/2}.$$

    - *(Uniform.)* If the $\beta_k$ are i.i.d. uniform on $[-1,1]$, then with $M = \min_{0 \le j \le n}\delta_j/|\sigma_j|$,

        $$p_{m,2k,n-m-2k} = c_{m,k}\,\frac{2^{1-d}}{d\prod_{i=0}^{n}\delta_i}\int_{m,k} M^d.$$

    - *(Differences of uniforms.)* If $\beta_k = a_k - b_k$ with all $a_k, b_k$ i.i.d. uniform on $[-1,1]$, then with $M$ as above and $K_i$ the $i$-th elementary symmetric polynomial of $(\delta_0/|\sigma_0|,\dots,\delta_n/|\sigma_n|)$ ($K_0 = 1$),

        $$p_{m,2k,n-m-2k} = c_{m,k}\,\frac{2(-1)^d}{\prod_{j=0}^{n}\delta_j^2}\int_{m,k}\prod_{j=0}^{n}|\sigma_j|\sum_{i=0}^{d}(-1)^i\frac{K_i}{2d-i}M^{2d-i}.$$

2. *(Expected numbers.)* The expected numbers of internal and of stable internal equilibria are $E(d) = \sum_m m\,p_m$ and $SE(d) = \tfrac12 E(d)$.
3. *(Universal bounds, symmetric case.)* If the $\beta_k$ are i.i.d. and symmetric, then by Descartes' rule of signs

    $$p_m \le \frac{1}{2^{d-1}} \sum_{\substack{j \ge m \\ j - m \text{ even}}} \binom{d-1}{j} = \frac{1}{2^d}\Big[\sum_{j=0}^{d-1-m}\binom{d-1}{j} + \binom{d-2}{m-1}\Big].$$

    Consequently $0 \le p_m \le \tfrac12$ for all $m$, $p_{d-1} \le 2^{-(d-1)}$, $p_{d-2} \le (d-1)2^{-(d-1)}$, and $p_{d-1}, p_{d-2} \to 0$ as $d \to \infty$.

4. *(Asymmetric case.)* If the $\beta_k$ are independent with $\mathbb{P}(\beta_k > 0) = \alpha$ and $\mathbb{P}(\beta_k < 0) = 1-\alpha$ for all $k$ (Section 4.2 of the source; its Section 1 prints this case as "$\mathbb{P}(\beta_k>0)=\mathbb{P}(\beta_k<0)=\alpha$", which would force $\alpha=1/2$), the same Descartes bound holds with sign-change probabilities computed recursively in $\alpha$; in particular for $d = 2$, $p_0 = \alpha^2 + (1-\alpha)^2$ and $p_1 = 2\alpha(1-\alpha)$, and for $d = 3$, $p_1 = 2\alpha(1-\alpha)$.

## Expansion

Counting equilibria reduces to counting positive roots of a random polynomial. Zaporozhets' formula changes variables from coefficients to roots, with Jacobian the Vandermonde determinant, and integrates the coefficient density over configurations with the required numbers of positive, negative and complex roots. Descartes' rule bounds the number of positive roots by the number of sign changes $v$ with the same parity, and for i.i.d. symmetric coefficients the sign pattern is uniform on $\{\pm\}^d$, so $v$ is Binomial$(d-1, 1/2)$. The Gaussian, uniform and difference formulas integrate $|a|^n$ against the density of $(\delta_j\beta_j)_j$ in closed form: a Gaussian moment, $\int_{-M}^{M}|a|^n\,da$, and the expansion of $\prod_j(\delta_j - a|\sigma_j|)$ in powers of $a$. Two places differ from the source's printing. First, its formula (10) in Theorem 3.1 prints the density as "$p(a\sigma_0,\ldots,a\sigma_{n})$". The page writes $\rho(a\sigma_0, -a\sigma_1, \dots, (-1)^n a\sigma_n)$ because the coefficient of $t^{n-j}$ in $a\prod_i(t - z_i)$ is $(-1)^ja\sigma_j$. For $n = 1$ the printed version would count same-sign coefficients, whose root is negative. The three laws have densities that are even in each coordinate, so (19)–(21) are unaffected. Second, for the difference law the proof prints the density of $\beta_j$ as "$(1-|x|)\mathbb{1}_{[-1,1]}(x)$". For $a_j, b_j$ uniform on $[-1,1]$ the density is $(2-|x|)/4$ on $[-2,2]$, the law of $2\beta'_j$ with $\beta'_j$ of density $1-|x|$. Scaling every coefficient by $2$ does not move the roots, so (21) holds as printed. Equilibria alternate in stability along $(0,1)$, which halves the expected count for stable ones. Many internal equilibria, meaning many coexisting polymorphisms, are therefore exponentially unlikely in the number of players.

## Sources

- Manh Hong Duong, Hoang Minh Tran and The Anh Han, "On the distribution of the number of internal equilibria in random evolutionary games", Journal of Mathematical Biology 78 (2019), 331–371, <https://doi.org/10.1007/s00285-018-1276-0>; numbering as in arXiv:1711.03848: Theorems 1.1–1.2, Theorem 3.1 (formula (10)), Theorem 3.2 (formulas (19)–(21)), Corollary 3.3, Proposition 4.2, Theorem 4.5 and Theorem 4.10.
