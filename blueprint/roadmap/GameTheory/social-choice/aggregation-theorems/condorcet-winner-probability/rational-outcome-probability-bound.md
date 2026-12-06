# Probability of a rational outcome for low-influence rules

Fix three alternatives $a, b, c$ and a number of voters $n \ge 1$; each voter independently chooses one of the six strict rankings of $\{a, b, c\}$ uniformly at random. Let $f : \{-1, 1\}^n \to \{-1, 1\}$ be odd ($f(-x) = -f(x)$ for all $x$). The social preference between two alternatives is obtained by applying $f$ to the vector whose $i$-th entry is $1$ if voter $i$ prefers the first alternative of the pair and $-1$ otherwise, the same $f$ being used for each of the three pairs; the outcome is *rational* if the three pairwise social preferences are not cyclic. The influence $\mathrm{Inf}_i(f)$ of voter $i$ is the influence of the coordinate $i$ on $f$; since $f$ takes the values $\pm 1$, it is the probability, for $x$ uniform on $\{-1,1\}^n$, that changing the $i$-th coordinate of $x$ changes $f(x)$.

Then for every $\varepsilon > 0$ there is $\tau > 0$ such that for every $n \ge 1$ and every odd $f : \{-1, 1\}^n \to \{-1, 1\}$ with $\mathrm{Inf}_i(f) \le \tau$ for all $i$, the probability of a rational outcome is at most

$$\frac34 + \frac{3}{2\pi} \arcsin\frac13 + \varepsilon \approx 0.9123 + \varepsilon.$$

## Remarks

The source states the asymptotic form ("$o_n(1)$ influences"); the quantified form above is that statement.

## Proof sketch

By Kalai's formula the probability is $\frac34 - \frac34\mathrm{Stab}_{-1/3}[f]$, which equals $\frac34 + \frac34\mathrm{Stab}_{1/3}[f]$ because $f$ is odd. An odd $f$ has mean $0$, so Majority Is Stablest bounds $\mathrm{Stab}_{1/3}[f]$ by $\frac{2}{\pi}\arcsin\frac13 + \frac43\varepsilon$ once all influences are small enough.

## Depends on

- [Influence of a coordinate](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence.md)

## Proof depends on

- [Influence of a Boolean function as a flip probability](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence-eq-expect-ite-ne.md)
- [Kalai's formula for the probability of a Condorcet winner](kalais-formula-for-condorcet-winners.md)
- [Odd functions have odd-degree Fourier weight](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/odd-function-noise-stability.md)
- [Majority Is Stablest](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/majority-is-stablest.md)

## Sources

- E. Mossel, R. O'Donnell and K. Oleszkiewicz, "Noise stability of functions with low influences: invariance and optimality", *Annals of Mathematics* 171(1) (2010), 295–341, <https://annals.math.princeton.edu/2010/171-1/p05>; extended abstract in *Proceedings of the 46th Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2005), 21–30. Theorem 2.9, with Kalai's identity recalled in Section 2.3.1.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014; author's corrected electronic edition with unchanged numbering, <https://arxiv.org/abs/2105.10386>. Theorem 2.56, the Majority Is Stablest Theorem, and the closing paragraph of Section 11.7, which combines them through (11.38).
