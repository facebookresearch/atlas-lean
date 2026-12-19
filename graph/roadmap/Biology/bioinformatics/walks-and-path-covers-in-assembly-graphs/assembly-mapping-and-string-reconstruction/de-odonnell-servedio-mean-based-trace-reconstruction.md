# De-O'Donnell-Servedio and Nazarov-Peres trace reconstruction bound

An unknown binary string of length n sent through a deletion channel with fixed deletion probability can be reconstructed with high probability from exp(O(n^(1/3))) independent traces, and algorithms using only the means of trace bits need exp(Ω(n^(1/3))) traces.

Fix $q\in(0,1)$. For $x\in\{0,1\}^n$, a trace of $x$ is obtained by deleting each position independently with probability $q$ and concatenating the remaining bits. An algorithm receives $T$ independent traces of the same unknown $x$; it is mean-based if it uses the traces only through the empirical means of the trace bits at each position (padding traces with zeros to length $n$).

**Theorem (De–O'Donnell–Servedio, 2019).** Under the hypotheses above (Theorems 1.1 and 1.2 of the source) there are constants $c_1,c_2>0$ depending only on $q$ such that a mean-based algorithm reconstructs every $x\in\{0,1\}^n$ with probability tending to $1$ from $T=\exp(c_1n^{1/3})$ traces, while every mean-based algorithm that succeeds with probability at least $\tfrac23$ for all $x$ needs $T\ge\exp(c_2n^{1/3})$ traces:

$$
T=\exp\big(O(n^{1/3})\big)\ \text{suffices},\qquad T=\exp\big(\Omega(n^{1/3})\big)\ \text{is necessary for mean-based algorithms}.
$$

The upper bound was obtained independently by Nazarov and Peres (Trace reconstruction with exp(O(n^{1/3})) samples, Proceedings of the 49th Annual ACM Symposium on Theory of Computing, 2017). For the upper bound, the difference of the mean vectors of two distinct strings is encoded by a polynomial with coefficients in $\{-1,0,1\}$, which is shown to be at least $\exp(-Cn^{1/3})$ in absolute value somewhere on the arc $\{e^{i\vartheta}:\lvert\vartheta\rvert\le n^{-1/3}\}$; the trace-bit means are then estimated by concentration of empirical averages. The lower bound constructs two strings whose mean vectors are exponentially close in $n^{1/3}$.

## Depends on

- [Binary deletion experiment and trace sample budgets](../../../../InformationTheory/channel-coding/trace-reconstruction/deletion-experiment.md)

## Proof depends on

- [Binary deletion experiment and trace sample budgets](../../../../InformationTheory/channel-coding/trace-reconstruction/deletion-experiment.md)
- [Hoeffding's Inequality](../../../../Combinatorics/additive-combinatorics/additive-bases/essential-components/hoeffding-upper-tail.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Deletion channel, traces and mean-based statistics.
2. Reduction to lower bounds for polynomials with coefficients in {-1,0,1} on a complex arc.
3. Upper bound exp(O(n^{1/3})) and matching lower bound for mean-based algorithms.

## Sources

- [A. De, R. O'Donnell and R. A. Servedio, *Optimal mean-based algorithms for trace reconstruction*, The Annals of Applied Probability (2019)](https://doi.org/10.1214/18-aap1394)
