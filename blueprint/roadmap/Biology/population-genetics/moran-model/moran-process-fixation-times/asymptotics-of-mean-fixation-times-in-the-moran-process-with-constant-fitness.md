# Asymptotics of mean conditional fixation times in the Moran process with constant fitness

**Model.** In the Moran process with population size $N$, types A and B have constant (frequency-independent) fitnesses $r$ and $1$, $r \ne 1$, $r > 0$. In each time step one individual is chosen to reproduce with probability proportional to fitness and its offspring replaces an individual chosen uniformly at random. Let $t_i$ be the mean number of steps to absorption (fixation of either type) from $i$ A individuals, and $t^N_i$, $t^0_i$ the mean absorption times conditioned on fixation of A, respectively of B. The mean conditional fixation time of a single mutant, $t_{\mathrm{fix}} = t^N_1$, is the same for a single A mutant and a single B mutant. Let $\gamma$ be the Euler–Mascheroni constant.

**Theorem (single mutant).** As $N \to \infty$,

$$t_{\mathrm{fix}} = N\,\frac{r+1}{|r-1|}\Big[\log N + \gamma + \log\big(1 - \min(r, r^{-1})\big)\Big] - \frac12\Big(\frac{r+1}{r-1}\Big)^2 + O(1/N).$$

For the unconditional absorption times,

$$t_1 = \frac{r+1}{r}N\log N + \Big[\frac{r+1}{r}\gamma + \log(1 - r^{-1})\Big]N - \frac{1+r^2}{2r(r-1)} + O(1/N)\quad (r>1),$$

$$t_1 = -\frac{\log(1-r)}{r}\,N + \frac{r}{1-r} + O(1/N)\quad (0<r<1).$$

**Theorem (fixed initial fraction).** For fixed rational $x \in (0,1)$ and $r > 1$, with $Nx$ an integer,

$$t^N_{Nx} = \frac{r}{r-1}N\log N + \frac{r}{r-1}N\Big(\gamma + \log(1 - \tfrac1r) + \log(1-x) - \tfrac1r\log x\Big) + \frac{r+1}{2(r-1)^2}\Big(\frac{r}{1-x} + \frac1x - 1\Big) + O(1/N),$$

$$t^0_{Nx} = \frac{1}{r-1}N\log N + \frac{1}{r-1}N\Big(\gamma + \log(1-\tfrac1r) - r\log(1-x) + \log x\Big) + \frac{r(r+1)}{2(r-1)^2}\Big(\frac{1}{1-x} + \frac{1}{rx} - 1\Big) + O(1/N),$$

and $t_{Nx}$ has the same expansion as $t^N_{Nx}$ up to $O(1/N)$ (fixation of the fitter type dominates). The case $0 < r < 1$ follows by exchanging the roles of the types. By contrast, under neutrality $t^N_{Nx} = -\frac{(1-x)\log(1-x)}{x}N^2 - \frac12 N + O(1)$.

## Remarks

The source prints both constant terms with a plus sign: its Theorem 1 gives $+\tfrac12\big(\tfrac{r+1}{r-1}\big)^2$ for $r > 1$ (eq. (30)) and $+\tfrac12\big(\tfrac{r+1}{1-r}\big)^2$ for $0 < r < 1$ (eq. (31)), and its Theorem 2 gives $+\tfrac{1+r^2}{2r(r-1)}$ for $r > 1$ (eq. (32)) (arXiv:2212.14748v2, Section 3); with these signs they fail, see the Expansion. Its proofs say that the expansions follow from its exact formulas (21) and (17) by the estimates of its Appendix A.

## Expansion

The mean times are explicit finite sums over the birth–death chain, built from terms $r^{\pm j}/j$ and $r^{\pm j}/(N-j)$. Their asymptotics follow from sharp estimates such as $\sum_{j=1}^{N-1} r^j/j = \frac{r^N}{N}\big[\frac{1}{r-1} + O(1/N)\big]$ for $r>1$ and $-\log(1-r) + O(r^N/N)$ for $r<1$, together with harmonic-number expansions $H_N = \log N + \gamma + O(1/N)$.

The following is derived here, not stated in the source. At $r = 2$ the source's exact formula (21) reads $t_{\mathrm{fix}} = \frac{N}{1-2^{-N}}\big[3(1+2^{-N})H_{N-1} - 2^{1-N}S_+ - 2S_-\big]$ with $S_\pm = \sum_{k=1}^{N-1}\big(\frac{1}{N-k} + \frac{1}{2k}\big)2^{\pm k}$. By the estimates above, $H_{N-1} = \log N + \gamma - \frac{1}{2N} + O(N^{-2})$, $2^{1-N}S_+ = 2\log 2 + \frac1N + O(N^{-2})$ and $2S_- = \log 2 + \frac2N + O(N^{-2})$, so $t_{\mathrm{fix}} = 3N(\log N + \gamma - \log 2) - \frac92 + O(1/N)$: the constant term is $-\frac12\big(\frac{r+1}{r-1}\big)^2 = -\frac92$, not $+\frac92$. The first-step equations of the chain, solved in exact rational arithmetic, agree: $t_{\mathrm{fix}} - 3N(\log N + \gamma - \log 2)$ is $-4.6689$, $-4.5811$ and $-4.5398$ at $N = 40$, $80$ and $160$, and $t_1 - \big(\frac32 N\log N + (\frac32\gamma - \log 2)N\big)$ is $-1.2802$, $-1.2646$ and $-1.2572$, which tends to $-\frac{1+r^2}{2r(r-1)} = -\frac54$. By the duality $r \mapsto 1/r$ the same values of $t_{\mathrm{fix}}$ hold at $r = \tfrac12$, and at $r = 3$ the exact differences tend to $-2$ and $-\tfrac56$.

## Sources

- Rosângela A. Pires and Armando G. M. Neves, "Asymptotic behavior of mean fixation times in the Moran process with frequency-independent fitnesses", J. Math. Biol. 88 (2024), 12, <https://doi.org/10.1007/s00285-023-02032-1>. Numbering follows the arXiv version, arXiv:2212.14748 (2022): Theorems 1–5 and the summation estimates (Theorems 6–9), <https://doi.org/10.48550/arXiv.2212.14748>.
