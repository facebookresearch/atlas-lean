# Parallel trade-off for linear-memory Baum–Welch

In linear-memory Baum–Welch training, each free parameter's expected count comes from its own forward-only scan, and the scans are independent. This page asks how memory and time trade against each other when several of these scans run at the same time, for an HMM that may read several sequences at once.

**Setting.** Consider an HMM with $M$ states including silent Start and End. $T_{\max}$ is the maximum number of states any state connects to. The count $T$ is the number of free transition parameters, and $E$ is the number of free emission parameters. "The recursions" are the $T+E$ forward-only recursions, one per free parameter, each of which computes that parameter's expected count for one Baum–Welch iteration in a single left-to-right scan. An $n$-dimensional HMM reads $n$ sequences at once, each of length $L$; a pair HMM has $n = 2$. The number $c \in \{1, \dots, T+E\}$ counts how many of the recursions run simultaneously, and $\lceil\cdot\rceil$ rounds up to an integer.

**Theorem.** For an $n$-dimensional HMM (e.g. a pair HMM, $n=2$) on sequences of length $L$, running $c$ of the $T + E$ recursions in parallel uses $O(L^{n-1} M c)$ memory and $O(L^n M T_{\max} \lceil (T+E)/c \rceil)$ time.

## Depends on

- [One Baum-Welch step](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/baum-welch-algorithm/em-step.md)
- [Forward-only transition-count recursion](forward-only-transition-count-recursion.md)
- [Baum–Welch iteration in linear memory](baum-welch-iteration-in-linear-memory.md)

## Proof depends on

- [Forward-only transition-count recursion](forward-only-transition-count-recursion.md)
- [Baum–Welch iteration in linear memory](baum-welch-iteration-in-linear-memory.md)

## Expansion

The cost is one forward-sized scan per free parameter. For an $n$-dimensional HMM, one scan keeps a slice of $O(L^{n-1}M)$ values and takes $O(L^n M T_{\max})$ time. Running $c$ scans at once therefore keeps $c$ slices, and $\lceil (T+E)/c \rceil$ rounds of $c$ scans cover all $T+E$ parameters.

The source states this trade-off with formulas that disagree with each other and with this count. After Theorem 2 it gives $O(Mc)$ memory and $O(LMT_{\max}(T+E-c))$ time when $c$ parameters are computed in parallel. The Abstract and the Discussion instead pair a time of $L^n M T_{\max} c$ with a memory of $L^{n-1} M (T+E-c)$. The bound above comes from the per-scan costs rather than from either of those formulas.

## Sources

- I. Miklós, I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6:231 (2005), resource analysis following Theorem 2 (Methods and results, third bullet), Abstract (Results) and Discussion and Conclusion, which state the parallel trade-off in differing forms, <https://doi.org/10.1186/1471-2105-6-231>, PMCID PMC1262623.
