# Hidden Markov model with start and end states

A hidden Markov model with a set of states
$S$, an alphabet $O$ and weights in $R$ consists of a start state and an end state in $S$, a
transition weight $T_{i,j} \in R$ from each state $i$ to each state $j$, and an emission weight
$E_i(y) \in R$ for each state $i$ and letter $y$.

No normalization of the weights and no condition on the start and end states is required; the
source takes the weights to be transition probabilities $T_{i,j}$ and emission probabilities
$E_i(y)$ in $\mathbb{R}$.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, subsections "Baum-Welch training" and "Baum-Welch training using the forward and backward algorithm" (the Start and End states).
