# Forward-only transition-count recursion

Baum–Welch training of a hidden Markov model needs, for each transition $i \to j$, the expected number of times a training sequence uses it. This page asks how to compute that weighted count with a single left-to-right scan, without a backward pass, and what memory and time the scan costs.

**Setting.** Consider an HMM with $M$ states including silent Start and End. It has transition probabilities $T_{i,j}$ for going from state $i$ to state $j$ and emission probabilities $E_i(y)$ for emitting letter $y$ in state $i$. Let $X = x_1 \cdots x_L$ be a sequence of length $L$. Write $X_k = x_1 \cdots x_k$ for its prefix up to position $k$, $s(x_k)$ for the state that reads $x_k$, and $P(X)$ for the probability of $X$. The forward probabilities are $f(X_k, i) = P(x_1, \dots, x_k, s(x_k) = i)$ and the backward probabilities are $b(X_k, i) = P(x_{k+1}, \dots, x_L \mid s(x_k) = i)$. Let

$$t_{i,j}(X) = \sum_{k} f(X_k, i)\, T_{i,j}\, E_j(x_{k+1})\, b(X_{k+1}, j).$$

Here $t_{i,j}(X)$ equals the sum over all state paths of their probability times their number of $i \to j$ transitions. Write $[\,\cdot\,]$ for the indicator that is $1$ when the condition inside holds and $0$ otherwise.

**Theorem.** Define $t_{i,j}(X_k, l)$ as the weighted sum, over state paths for $x_1 \cdots x_k$ ending in state $l$ at position $k$, of path probability times number of $i\to j$ transitions. Initialize $f(X_0, m) = [m = \mathrm{Start}]$ and $t_{i,j}(X_0, m) = 0$, and recurse

$$f(X_{k+1}, m) = \sum_{n=1}^M f(X_k, n)\, T_{n,m}\, E_m(x_{k+1}),$$

$$t_{i,j}(X_{k+1}, m) = \sum_{n=1}^M t_{i,j}(X_k, n)\, T_{n,m}\, E_m(x_{k+1}) + [m = j]\, f(X_k, i)\, T_{i,j}\, E_j(x_{k+1}),$$

finishing with $P(X) = \sum_n f(X_L, n) T_{n,\mathrm{End}}$ and $t_{i,j}(X) = \sum_n t_{i,j}(X_L, n)\, T_{n,\mathrm{End}} + [j = \mathrm{End}]\, f(X_L, i)\, T_{i,\mathrm{End}}$. This computes $t_{i,j}(X)$ in $O(M)$ memory and $O(L M T_{\max})$ time, where $T_{\max}$ is the maximum number of states any state connects to.

## Depends on

- [Backward probabilities](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/backward.md)
- [The expected transitions from forward-backward](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/baum-welch-algorithm/trans-count-eq.md)
- [Forward value of a sequence under a profile HMM](../forward.md)

## Proof depends on

- [Forward value of a sequence under a profile HMM](../forward.md)

## Expansion

The proof is induction on $k$. A path ending in $m$ at position $k+1$ either extends a path ending in some $n$ at position $k$ without adding an $i \to j$ step, in which case it carries over its count (the first term). Otherwise $m = j$ and the last step is $i \to j$, so the path gains one extra count and contributes its plain probability $f(X_k, i)T_{i,j}E_j(x_{k+1})$ once. The recursion keeps only one slice of $f$ and $t_{i,j}$ values per position, so it needs no backward pass, recursion or checkpointing.

## Sources

- I. Miklós, I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6:231 (2005), Theorem 1 (Equations 3–4), <https://doi.org/10.1186/1471-2105-6-231>, PMCID PMC1262623.
