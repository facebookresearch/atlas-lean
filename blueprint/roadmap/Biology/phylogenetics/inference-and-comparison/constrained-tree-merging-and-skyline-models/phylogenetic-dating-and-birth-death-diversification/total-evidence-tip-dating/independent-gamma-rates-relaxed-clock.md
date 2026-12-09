# Independent gamma rates relaxed clock

Let a clock tree have branch durations $\Delta_e > 0$ in time units and a base clock rate $c > 0$, so that branch $e$ has expected length $\ell_e = c\,\Delta_e$ in substitutions per site. Under the independent gamma rates (IGR) relaxed clock with variance-increase parameter $\sigma^2 > 0$, the effective length $B_e$ of branch $e$ (the length that enters the substitution likelihood) is drawn independently across branches as

$$B_e \;\sim\; \mathrm{Gamma}\bigl(\text{shape } \ell_e/\sigma^2,\ \text{scale } \sigma^2\bigr), \qquad \mathbb{E} B_e = \ell_e, \quad \operatorname{Var} B_e = \sigma^2 \ell_e .$$

Equivalently, the average rate on the branch is $c\,B_e/\ell_e$. The model has no time structure: if a branch of expected length $\ell$ is subdivided at an unsampled point into pieces of expected lengths $\ell_1 + \ell_2 = \ell$ with independent IGR effective lengths $B_1$ and $B_2$, then $B_1 + B_2$ has exactly the law $\mathrm{Gamma}(\ell/\sigma^2, \sigma^2)$ of the undivided branch. Hence the law of the total effective length along any path depends only on its total expected length, not on how the path is broken into branches.

## Sources

- F. Ronquist, S. Klopfstein, L. Vilhelmsen, S. Schulmeister, D. L. Murray, A. P. Rasnitsyn, "A total-evidence approach to dating with fossils, applied to the early radiation of the Hymenoptera", *Systematic Biology* 61(6) (2012) 973–999, Materials and Methods, "Outline of Analyses" (description of the TK02, CPP and IGR relaxed-clock models) and "Relaxed-Clock Prior Parameters" (Figure 2), <https://doi.org/10.1093/sysbio/sys058> (PMC3478566).
