# Law of the iterated logarithm at the critical fitness

In the species survival model of Guiol, Machado and Schinazi, let $\tfrac12 < p < 1$ and $q = 1 - p$. The number $X_n$ of living species starts at $X_0 = 0$; at each step, independently of all other steps, a new species is born with probability $p$, and otherwise the least fit living species dies (nothing happens if none is alive). Each newborn species receives a uniform $[0,1]$ fitness, independent of all other fitnesses and of the births and deaths. Fix a level $f \in (0,1)$ and let $L_n$ be the number of living species with fitness below $f$, $R_n$ the number of living species with fitness at least $f$, and $B_n$ the number of species with fitness at least $f$ born by time $n$. The **critical fitness** is

$$f_c = \frac{q}{p}.$$

At $f = f_c$, $B_n - R_n$ counts the fit species that have died by time $n$.

**Theorem.** At $f = f_c$:

(1) Almost surely,

$$\limsup_{n\to\infty}\frac{B_n - R_n}{\sqrt{4qn\ln\ln n}} = 1.$$

(2) In distribution,

$$\frac{B_n - R_n}{\sqrt{2qn}} \Longrightarrow |N(0,1)|.$$

(3) $(L_n)$ is a Markov chain that moves up with probability $q$, down with probability $q$ and otherwise stays put, a step down from $0$ leaving it at $0$; almost surely it visits every state infinitely often, and every species born with fitness below $f_c$ eventually dies.

## Remarks

The source's claims beyond the statement above. Ben-Ari, Matzavinos and Roitershtein, Section 1: "Notice that when it is not at zero, the process $L$ evolves as a nearest-neighbor random walk with probability $pf$ of jumping to the right, probability $q$ of going to the left, and probability $1 - pf - q$ of staying put. When at zero, $L_n$ jumps to the right with probability $pf$, and stays put with the complementary probability $1 - pf$. Thus $L$ is a Markov chain. Since $p > q$, it is positive recurrent if $pf < q$, null-recurrent if $pf = q$, and is otherwise transient." On the earlier result of Guiol, Machado and Schinazi (same section): "It is shown in [7] that when $f = f_c$, we have that for any $\varepsilon > 0$

$$0 \le \limsup_{n \to \infty} \frac{B_n - R_n}{n^{1/2+\varepsilon}} \le \frac{2}{q}, \quad \text{a.s.,} \qquad (1)$$

while each species with fitness less than the critical value disappears after a finite (random) time. It follows from (1) that the distribution of species with fitness higher than $f_c$ approaches a uniform law." After Theorem 1: "Hence the theorem implies that this uniform law on $(f_c, 1)$ is the limiting distribution for the fitness of a randomly chosen species being alive at time $n$ and having fitness larger than $f_c$."

## Expansion

Derived here, not stated by the cited sources, except where the source is credited. A fit species can die only when there is no unfit species alive, i.e. when $L_n = 0$ and a death occurs while the population is not empty. The source writes $B_n - R_n = \eta_n - \sum_{i=0}^{n-1} J_i s_i$, where $\eta_n$ is the number of steps $i < n$ that attempt a death while $L_i = 0$ and the subtracted sum counts the death attempts on an empty population, of which there are almost surely finitely many (its Section 2.1). So, up to that correction, $B_n - R_n$ is a local time of the null-recurrent walk $L$ at zero. At $f = f_c$ the walk $L$ has zero drift away from $0$ and step variance $2q$ per unit time, so its local time at $0$ behaves like that of a reflected Brownian motion. The key estimate, the source's Lemma 1, is the law of the iterated logarithm $\liminf_m T_m/(m^2/(2\ln\ln m)) = 1$ a.s., where $T_m$ is the total length of the skeletons of the first $m$ excursions of $L$ from $0$ (the excursions with their holding steps removed), distributed as the total length of the first $m$ excursions from zero of a simple symmetric random walk (its Section 2.1). The time of the $m$-th return of $L$ to $0$ is asymptotically $T_m/(2q)$ (its (5) and (6)), and inverting gives the stated $\limsup$; the distributional limit matches Lévy's identity $\ell_t \stackrel{d}{=} |W_t|$ for Brownian local time.

## Sources

- Iddo Ben-Ari, Anastasios Matzavinos, Alexander Roitershtein, "On a species survival model", arXiv (2010). Section 1 (description of the GMS model, processes $L$, $R$, $B$, critical value $f_c$, Theorem 1), Lemma 1 and its proof. <https://doi.org/10.48550/arXiv.1006.2585>. Published version: Electronic Communications in Probability 16 (2011), 226–233, <https://doi.org/10.1214/ecp.v16-1625>; locators above refer to the arXiv version.
