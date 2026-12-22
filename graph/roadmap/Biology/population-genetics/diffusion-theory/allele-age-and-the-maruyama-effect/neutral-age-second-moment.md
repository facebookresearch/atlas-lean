# Second moment of the age of a neutral allele

Let $x \in (0, 1)$, let $X$ be a [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with $\sigma = 0$ under a probability measure $P_x$ with $X_0 = x$ almost surely, the neutral Wright–Fisher diffusion with time in units of $2N$ generations, and write $T_y = \inf\{t \ge 0 : X_t = y\}$ and $\tau = T_0 \wedge T_1$, its [absorption time](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md). Let $f_x$ be the density of the age of an allele observed at frequency $x$, which by [the age of a neutral allele as its conditional time to loss](neutral-age-as-conditional-loss-time.md) is the density of $\tau$ under $P_x(\,\cdot \mid T_0 < T_1)$. Then $\tau$ is square-integrable under $P_x(\,\cdot \mid T_0 < T_1)$ and

$$\int_0^\infty t^2 f_x(t)\,dt = E_x[\tau^2 \mid T_0 < T_1] = 8\Bigl(\frac{x\log x}{1 - x} - \int_0^x \frac{\log z}{1 - z}\,dz\Bigr),$$

that is, $32N^2$ times the bracket in generations squared. Since the mean age is $E_x[\tau \mid T_0 < T_1] = -2x\log x/(1 - x)$, the variance of the age is

$$8\Bigl(\frac{x\log x}{1 - x} - \int_0^x \frac{\log z}{1 - z}\,dz\Bigr) - \frac{4x^2\log^2 x}{(1 - x)^2}.$$

## Remarks

Kimura and Ohta (1973) define the mean square age of an allele now at frequency $x$ as $T_2/T_0$ with $T_i = \int_0^\infty t^i\phi(p, x; t)\,dt$, $\phi$ the transition density from frequency $p$, in the limit $p \to 0$; they obtain it by solving the equation $\frac{1}{4N_e}\frac{d^2}{dx^2}\{x(1 - x)T_2\} + 2T_1 = 0$, their (9), and their (14) is the display above in generations, with $N_e$ the variance effective size for $N$. They note that it equals the mean square time until extinction of an allele at frequency $x$, excluding the cases of its fixation, which Kimura and Ohta (1969) give as (A7). Durrett states the second moment of $\tau$ conditioned on fixation, $8\bigl((1 - x)\log(1 - x)/x - \int_x^1 \log(1 - y)/y\,dy\bigr)$, and notes that it can be obtained from (A7) of Kimura and Ohta (1969), which is for conditioning on extinction and is written on the original time scale, a factor $(2N)^2$ larger.

Kimura and Ohta give as an example an allele at frequency $x = 1/10$, whose expected age is "roughly equal to" $N_e$ generations, with standard deviation $1.4N_e$ (abstract and p. 207).

## Proof sketch

This argument is the page's own; Kimura and Ohta (1973) instead solve (9) with $i = 2$, and Kimura and Ohta (1969) solve (A3) under the boundary conditions (A4) and (A5). By the Markov property at time $t$, on $\{t < \tau\}$ the conditional expectation of $(\tau - t)\mathbf 1\{T_0 < T_1\}$ given the path up to $t$ is $h(X_t)$, where $h(y) = E_y[\tau;\ T_0 < T_1] = (1 - y)\bar t_0(y) = -2y\log y$, the product of the [loss probability](../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md) $1 - y$ and the conditional mean time to loss of [the age page](neutral-age-as-conditional-loss-time.md). Writing $\tau^2 = 2\int_0^\tau(\tau - t)\,dt$ and applying Fubini's theorem and the [occupation-time formula](../sojourn-times-of-the-wright-fisher-diffusion/occupation-time-formula-under-selection.md) with $\sigma = 0$, whose sojourn density is then the [neutral Green's function](../sojourn-times-of-the-wright-fisher-diffusion/neutral-green.md) $G$ ([neutral case of the sojourn density](selection-green-zero.md)),

$$E_x[\tau^2;\ T_0 < T_1] = 2E_x\int_0^\tau h(X_t)\,dt = 2\int_0^1 G(x, y)\,h(y)\,dy,$$

which is finite since $h \le 2/e$ and $\tau$ is integrable. With $G(x, y) = 2(1 - x)/(1 - y)$ for $y \le x$ and $2x/y$ for $y > x$, and $\int_x^1 \log y\,dy = x - 1 - x\log x$, the right side is $8(1 - x)\bigl(-\int_0^x y\log y/(1 - y)\,dy\bigr) + 8x(1 - x + x\log x)$, and dividing by $1 - x$ and using $y/(1 - y) = 1/(1 - y) - 1$ gives the display. Durrett's Theorem 7.13 (if $f(x) = E_x\tau^k/k!$, then $E_x\tau^{k+1}/(k + 1)!$ solves $Lg = -f$), with $k = 1$ for the [diffusion conditioned on loss](diffusion-conditioned-on-loss.md), whose Green's function is $G(x, y)(1 - y)/(1 - x)$, gives the same integral. By [uniqueness in law](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md) it suffices to argue for the continuous realization, whose [whole-path Markov property](../construction-and-markov-properties-of-wright-fisher/strong-markov-property-of-the-wright-fisher-diff/cond-exp-modified-state-path-stopped-val.md) at the deterministic time $t$ gives the first step, applied to the bounded functionals $(\tau \wedge n)\mathbf 1\{T_0 < T_1\}$ and then by monotone convergence.

## Expansion

Derived here; no cited source states the following.

- Under $x \mapsto 1 - x$ and $y = 1 - z$, Durrett's second moment conditioned on fixation becomes the display: the reflected path $1 - X$ is [again a neutral solution](../fixation-and-absorption-in-the-wright-fisher-dif/one-sub.md) with the [same absorption time](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time-one-sub.md), absorbed at $1$ exactly when $X$ is absorbed at $0$.
- At $x = 1/10$ the mean age is $0.512$ and its standard deviation $0.673$, in units of $2N$ generations, that is $1.02N$ and $1.35N$ generations.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Age of a neutral allele as its conditional time to loss](neutral-age-as-conditional-loss-time.md)

## Proof depends on

- [Uniqueness in law for the neutral Wright–Fisher martingale problem](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md)
- [Whole-path strong Markov property of the neutral realization](../construction-and-markov-properties-of-wright-fisher/strong-markov-property-of-the-wright-fisher-diff/cond-exp-modified-state-path-stopped-val.md)
- [Kimura's loss probability, process form](../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md)
- [Kimura–Ohta mean absorption time, process form](../fixation-and-absorption-in-the-wright-fisher-dif/integral-absorption-time.md)
- [Occupation-time formula for the Wright–Fisher diffusion with selection](../sojourn-times-of-the-wright-fisher-diffusion/occupation-time-formula-under-selection.md)
- [Neutral case of the sojourn density](selection-green-zero.md)
- [Neutral Wright–Fisher Green's function](../sojourn-times-of-the-wright-fisher-diffusion/neutral-green.md)

## Sources

- M. Kimura and T. Ohta, The average number of generations until extinction of an individual mutant gene in a finite population, *Genetics* 63 (1969), 701–709, <https://doi.org/10.1093/genetics/63.3.701>: Appendix, (A1)–(A7), p. 708, the mean square time until extinction, and the variance, p. 709.
- M. Kimura and T. Ohta, The age of a neutral mutant persisting in a finite population, *Genetics* 75 (1973), 199–212, <https://doi.org/10.1093/genetics/75.1.199>: (2)–(4) and (9), pp. 200–201; (14) and the variance, p. 202; the example, abstract and p. 207; the agreement with the mean square extinction time, p. 208.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Theorem 7.17, (7.56), p. 288, the second moment conditioned on fixation, and the remark after it on (A7) of Kimura and Ohta (1969); Theorem 7.13, p. 275, the moment recursion; Example 7.29, pp. 290–291, the age density as the density of the time to loss. Section, equation and page numbers as in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>.
