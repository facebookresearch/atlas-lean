# Age of a neutral allele as its conditional time to loss

Let $x \in (0, 1)$, let $X$ be a [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with $\sigma = 0$ under a probability measure $P_x$ with $X_0 = x$ almost surely, the neutral Wright–Fisher diffusion with time in units of $2N$ generations, and write $T_y = \inf\{t \ge 0 : X_t = y\}$ and $\tau = T_0 \wedge T_1$, its [absorption time](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md). For $t > 0$ and $z, y \in (0, 1)$ let $p_t(z, y)$ be the density on $(0, 1)$ of the [neutral transition kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md) $K_t(z, \cdot)$, the [Gegenbauer series](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-1955-eigen-series-convergence-and-pde-for.md) of the [identification of the kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md). Then for every $t > 0$ the limit

$$f_x(t) = \lim_{\varepsilon \downarrow 0}\frac{p_t(\varepsilon, x)}{\int_0^\infty p_s(\varepsilon, x)\,ds}$$

exists, and $f_x$ is the density of $\tau$ under $P_x(\,\cdot \mid T_0 < T_1)$. Consequently

$$\int_0^\infty t\,f_x(t)\,dt = E_x[\tau \mid T_0 < T_1] = -\frac{2x\log x}{1 - x},$$

the [neutral conditional mean time to loss](../selection-duality-and-general-one-dimensional-di/neutral-loss-time.md) $\bar t_0(x)$.

## Remarks

$f_x(t)$ is the density at $t$ of the age of an allele observed at frequency $x$ that arose at a frequency $\varepsilon \to 0$, so the display says that the mean age of a neutral allele at frequency $x$ is $\bar t_0(x)$, or $-4Nx\log x/(1 - x)$ generations. Durrett argues by reversibility: with the speed measure $m(y) = 1/(y(1 - y))$ of the neutral diffusion, $m(\varepsilon)p_t(\varepsilon, x) = m(x)p_t(x, \varepsilon)$ by (7.30), so the factors of $m$ cancel and $f_x(t) = \lim_{\varepsilon \downarrow 0}p_t(x, \varepsilon)/\int_0^\infty p_s(x, \varepsilon)\,ds$, the density of the time at which the path from $x$ hits $0$. He attributes the mean to Kimura and Ohta (*Genetics* 75 (1973), 199–212) and says he learned the argument from Griffiths (*Theor. Popul. Biol.* 64 (2003), 241–251).

By [uniqueness in law](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md) and the [one-time law of the realization](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/map-modified-state.md), $K_t(x, \cdot)$ is the law of $X_t$. Since $X$ is a [martingale](../construction-and-markov-properties-of-wright-fisher/absorption-of-the-neutral-wright-fisher-martinga/martingale-of-neutral.md) that is [absorbed](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md) at $0$ or $1$, $P_x(T_0 < T_1 \mid \mathcal F_t) = 1 - X_t$ on $\{t < \tau\}$, so $P_x(t < \tau,\ T_0 < T_1) = \int_0^1(1 - y)\,p_t(x, y)\,dy$, whose time derivative is $-\frac12p_t(x, 0)$ by the forward equation of the Gegenbauer series, while $\int_0^\infty p_s(\varepsilon, x)\,ds$ is the [neutral Green's function](../sojourn-times-of-the-wright-fisher-diffusion/neutral-green.md) $G(\varepsilon, x) = 2\varepsilon/x$ for $\varepsilon < x$. Integrating in $t$, $E_x[\tau;\ T_0 < T_1] = E_x\int_0^\tau(1 - X_t)\,dt = \int_0^1G(x, y)(1 - y)\,dy$ by the [Green-function occupation formula](../selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md), and dividing by the [loss probability](../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md) $1 - x$ gives $\bar t_0(x)$, as in the [conditional loss time as a sojourn integral](../selection-duality-and-general-one-dimensional-di/integral-neutral-green-mul-one-sub-div.md). Under $P_x(\,\cdot \mid T_0 < T_1)$, $X$ is the [diffusion conditioned on loss](diffusion-conditioned-on-loss.md) with $h(y) = 1 - y$ and drift $-y$. The same value is the [mean age of a neutral allele](mean-age-zero.md) $a_0(x)$, obtained from the Maruyama–Kimura sojourn densities.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Transition kernel of the neutral Wright–Fisher diffusion](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md)
- [Convergence and PDEs of the neutral Gegenbauer series](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-1955-eigen-series-convergence-and-pde-for.md)
- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md)
- [Neutral conditional mean time to loss](../selection-duality-and-general-one-dimensional-di/neutral-loss-time.md)

## Proof depends on

- [Uniqueness in law for the neutral Wright–Fisher martingale problem](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md)
- [The one-time law of the realization is the neutral kernel](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/map-modified-state.md)
- [The neutral allele frequency is a martingale](../construction-and-markov-properties-of-wright-fisher/absorption-of-the-neutral-wright-fisher-martinga/martingale-of-neutral.md)
- [Absorption in finite time](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [Kimura's loss probability, process form](../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)
- [Neutral Wright–Fisher Green's function](../sojourn-times-of-the-wright-fisher-diffusion/neutral-green.md)
- [Neutral conditional loss time as a sojourn integral](../selection-duality-and-general-one-dimensional-di/integral-neutral-green-mul-one-sub-div.md)

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Example 7.29, "Age of alleles", pp. 290–291; (7.30), p. 273, for the reversibility; Example 7.28 and (7.51), pp. 288–289, for the conditioned Green's function. Section, equation and page numbers as in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>.
