# Fast adaptation on equal effects above threshold

This page asks how long a monomorphic population in the weak-mutation regime needs to climb the equal-effects additive landscape to its peak, or to within a given number of mutations of it, when selection strength is at least logarithmic in the number of sites under selection.

**Model.** A monomorphic population of size $N$ has genotype $x \in \{0,1\}^n$. Each step a uniformly random site is mutated, and the mutant replaces the resident with Kimura's fixation probability

$$p_{\mathrm{fix}}(\Delta f) = \frac{1 - e^{-2\beta\Delta f}}{1 - e^{-2N\beta\Delta f}},$$

where $\Delta f$ is the fitness difference and $\beta > 0$ the selection strength; time is counted in mutation trials. The equal-effects additive landscape is $f_{\mathrm{eq}}(x) = \sum_i x_i$. Its peak is the all-ones genotype $1^n$, and $p_{\mathrm{fix}}(1)$ is the fixation probability of a mutation that raises $f_{\mathrm{eq}}$ by one. A genotype's distance from the peak is its number of zeros $n - x$, which is the number of mutations still needed to reach $1^n$; $a$ denotes such a number of mutations. $O(n)$ stands for a term at most a constant times $n$, and $a = \Theta(n)$ means that $a$ lies between two positive constant multiples of $n$.

**Drift.** On $f_{\mathrm{eq}}$ with $x$ ones, the expected progress per trial is

$$\Delta(x) = p_{\mathrm{fix}}(1)\Big[\frac{n-x}{n} - \frac{x}{n}\,e^{-2(N-1)\beta}\Big],$$

using $p_{\mathrm{fix}}(-1)/p_{\mathrm{fix}}(1) = e^{-2(N-1)\beta}$.

**Theorem.** If $2(N-1)\beta \ge \ln(cn)$ for a constant $c > 1$, the expected time to reach the peak $1^n$ of $f_{\mathrm{eq}}$ from any start is at most

$$\frac{1}{p_{\mathrm{fix}}(1)}\Big[\frac{cn}{c-1} + n\ln\frac{cn-1}{c-1}\Big] = \frac{n\ln n + O(n)}{p_{\mathrm{fix}}(1)},$$

and a genotype within $a$ mutations of the peak is reached in expected time $\big(n\ln(n/a) + O(n)\big)/p_{\mathrm{fix}}(1)$, which is linear in $n$ for $a = \Theta(n)$.

## Depends on

- [Closed form of Kimura's fixation probability](../../population-genetics/moran-model/kimura-fixation-half.md)

## Proof depends on

None.

## Expansion

The variable drift theorem bounds the expected time to go from distance $X_0$ to distance below $a$ by $a/h(a) + \int_a^{X_0} dx/h(x)$ whenever the drift toward the target is at least an increasing positive function $h$ of the distance. Under the threshold, with $z = n - x$ remaining zeros, $\Delta \ge p_{\mathrm{fix}}(1)\,(cz - 1)/(cn) = h(z)$, and integrating gives the $n\ln n$ bound, dominated by the last few beneficial mutations, which are rare ($z/n$) and opposed by many deleterious ones ($x/n$).

## Sources

- J. P. Heredia, B. Trubenová, D. Sudholt, T. Paixão, "Selection limits to adaptive walks on correlated landscapes", Genetics 205:803–825 (2017), Results, equal-effects landscape, Eqs (3)–(5), <https://doi.org/10.1534/genetics.116.189340>, PMCID PMC5289853.
