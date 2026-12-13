# Total weight of a sequence under a hidden Markov model with start and end states

For a
hidden Markov model with a finite set of states and weights in a commutative semiring, letters
$x_1, x_2, \dots$ (the value `x 0` is not used) and $L \in \mathbb{N}$, the total weight $P(X)$ of
$X = x_1 \cdots x_L$, in the notation of the source, is the sum of the weights (`completeProb`) of
the complete state paths $z = (z_0, \dots, z_{L+1})$ with $z_0$ the start state and $z_{L+1}$ the
end state.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training", the probability $P(X)$ of sequence $X$.
