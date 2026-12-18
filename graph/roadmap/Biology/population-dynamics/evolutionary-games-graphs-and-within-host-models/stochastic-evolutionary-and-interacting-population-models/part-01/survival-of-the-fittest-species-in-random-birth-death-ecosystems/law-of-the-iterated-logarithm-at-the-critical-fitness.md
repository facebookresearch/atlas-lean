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

The source's claims beyond the statement above. Ben-Ari, Matzavinos and Roitershtein, Section 1: away from zero, the process $L$ moves as a nearest-neighbor random walk that takes a step to the right, with probability $pf$, to the left, with probability $q$, or stays where it is, with probability $1 - pf - q$; at zero, $L_n$ takes a step to the right, with probability $pf$, and otherwise, with probability $1 - pf$, stays; $L$ is therefore a Markov chain, and, as $p > q$, it is positive recurrent for $pf < q$, null-recurrent for $pf = q$ and transient in the remaining case. On the earlier result of Guiol, Machado and Schinazi (same section): [7] proves that for $f = f_c$ and every $\varepsilon > 0$

$$0 \le \limsup_{n \to \infty} \frac{B_n - R_n}{n^{1/2+\varepsilon}} \le \frac{2}{q}, \quad \text{a.s.,} \qquad (1)$$

whereas every species whose fitness is below the critical value vanishes after a time that is finite (and random); by (1), the fitness distribution of the species fitter than $f_c$ tends to a uniform law. After Theorem 1: the theorem thus makes this uniform law on $(f_c, 1)$ the limiting distribution of the fitness of a species chosen at random that is alive at time $n$ and has fitness above $f_c$.

## Sources

- Iddo Ben-Ari, Anastasios Matzavinos, Alexander Roitershtein, "On a species survival model", arXiv (2010). Section 1 (description of the GMS model, processes $L$, $R$, $B$, critical value $f_c$, Theorem 1), Lemma 1 and its proof. <https://doi.org/10.48550/arXiv.1006.2585>. Published version: Electronic Communications in Probability 16 (2011), 226–233, <https://doi.org/10.1214/ecp.v16-1625>; locators above refer to the arXiv version.
