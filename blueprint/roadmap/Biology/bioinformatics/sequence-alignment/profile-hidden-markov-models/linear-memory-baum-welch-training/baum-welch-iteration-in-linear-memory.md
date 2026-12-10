# Baum–Welch iteration in linear memory

One Baum–Welch iteration re-estimates every free transition and emission parameter of a hidden Markov model from expected counts. This page asks how much memory and time a whole iteration costs when each count comes from its own forward-only scan, run one after another, both for ordinary HMMs and for multidimensional models such as pair HMMs.

**Setting.** Consider an HMM with $M$ states including silent Start and End. It has transition probabilities $T_{i,j}$ for going from state $i$ to state $j$ and emission probabilities $E_i(y)$ for emitting letter $y$ in state $i$. Let $\mathcal S$ be a training set of sequences $X = x_1 \cdots x_L$ of length $L$, and write $P(X)$ for the probability of $X$. Let $t_{i,j}(X)$ be the sum over all state paths of their probability times their number of $i \to j$ transitions. Let $e_i(y, X)$ be the sum over all state paths of their probability times the number of times state $i$ reads letter $y$. One EM (Baum–Welch) iteration sets

$$T^{\mathrm{new}}_{i,j} = \frac{\sum_{X \in \mathcal S} t_{i,j}(X)/P(X)}{\sum_{j'}\sum_{X \in \mathcal S} t_{i,j'}(X)/P(X)}, \qquad E^{\mathrm{new}}_{i}(y) = \frac{\sum_{X \in \mathcal S} e_{i}(y,X)/P(X)}{\sum_{y'}\sum_{X \in \mathcal S} e_{i}(y',X)/P(X)}.$$

"The recursion" is the forward-only recursion that computes each such count in a single left-to-right scan. The count $T$ is the number of free transition parameters, and $E$ is the number of free emission parameters. $T_{\max}$ is the maximum number of states any state connects to. Checkpointing is the earlier forward–backward method that stores forward values only at checkpoint columns and recomputes the values between them during the backward pass. An $n$-dimensional HMM reads $n$ sequences at once, here each of length $L$; a pair HMM has $n = 2$.

**Theorem.** Running the recursion for all $T$ free transition and $E$ free emission parameters gives one Baum–Welch iteration in $O(M)$ memory and $O(LMT_{\max}(T+E))$ time, versus $O(M \log L)$ memory for checkpointing. For an $n$-dimensional HMM (e.g. a pair HMM, $n=2$) on sequences of length $L$, memory drops from $O(\log(L) L^{n-1} M)$ to $O(L^{n-1}M)$.

## Depends on

- [One Baum-Welch step](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/baum-welch-algorithm/em-step.md)
- [The expected transitions from forward-backward](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/baum-welch-algorithm/trans-count-eq.md)
- [Forward-only transition-count recursion](forward-only-transition-count-recursion.md)

## Proof depends on

- [Forward-only transition-count recursion](forward-only-transition-count-recursion.md)

## Expansion

The recursion keeps only one slice of values per position, so it needs no backward pass, recursion or checkpointing. The cost is one extra forward-sized scan per free parameter. Emission counts satisfy the same recursion with the indicator moved to emissions of letter $y$ in state $i$.

## Sources

- I. Miklós, I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6:231 (2005), resource analysis following Theorem 2 (Methods and results, first bullet) and Discussion and Conclusion, <https://doi.org/10.1186/1471-2105-6-231>, PMCID PMC1262623.
