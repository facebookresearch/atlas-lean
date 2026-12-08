# Unique t-mers in a random window

This page is about repeated $t$-mers in a random window used by the mod-minimizer. It answers how long the anchor length $t$ must be, compared with the window length, for a window to contain two identical $t$-mers only rarely.

**Setting.** Fix an alphabet $\Sigma$ of size $\sigma$, a window size $w \ge 1$ and a $k$-mer length $k$. A window is a string of $\ell = w+k-1$ characters. For an anchor length $t \le k$, such a window contains $w+k-t$ consecutive $t$-mers (substrings of length $t$). A uniformly random window has i.i.d. uniformly random characters of $\Sigma$. Here $\log_\sigma$ is the logarithm in base $\sigma$, and $o(1/(w+k-1))$ is a quantity whose ratio to $1/(w+k-1)$ tends to $0$ as $w+k-1 \to \infty$.

**Lemma.** For every $\epsilon > 0$, if $t > (3+\epsilon)\log_\sigma(w+k-1)$, the probability that a uniformly random window of $w+k-t$ $t$-mers contains two identical $t$-mers is $o(1/(w+k-1))$.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", Algorithms for Molecular Biology 20 (2025) 4, Lemma 1, <https://doi.org/10.1186/s13015-025-00270-0>, PMCID PMC11912762.
