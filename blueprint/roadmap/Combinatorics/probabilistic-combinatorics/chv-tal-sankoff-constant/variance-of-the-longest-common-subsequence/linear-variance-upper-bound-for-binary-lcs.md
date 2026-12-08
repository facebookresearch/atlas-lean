# Linear variance upper bound for binary LCS

Let $n\ge 1$, and choose $X$ and $Y$ independently and uniformly from $\{0,1\}^n$. If $L_n=\mathrm{LCS}(X,Y)$ is the length of a longest common subsequence, then

$$
\mathrm{Var}(L_n) \le \frac n2.
$$

## Depends on

- [The finite set of pairs of binary strings](../uniform-binary-string-pairs.md), with the uniform probability law on its $4^n$ elements.
- [Length of a longest common subsequence](../lcs-length.md)

## Proof depends on

- [Efron–Stein inequality for a finite product weight](../../../../Probability/concentration-inequalities/efron-stein-inequality/efron-stein-finite-iid-general.md), applied to the $2n$ independent uniform bits.

## Proof outline

Changing one letter of either word changes $L_n$ by at most one: delete that position from an optimal subsequence if it is used, then reverse the roles of the old and new words. An independent resampling leaves the letter unchanged with probability $1/2$. Each squared difference in the Efron–Stein bound thus has expectation at most $1/2$, giving $(1/2)(2n)(1/2)=n/2$.

## Sources

- J. Michael Steele, “An Efron–Stein Inequality for Nonsymmetric Statistics”, *The Annals of Statistics* (1986), <https://repository.upenn.edu/entities/publication/19ff7ab0-0ee2-47a7-9ea2-b499cd921ae2>.
- Christian Houdré and Ümit Işlak, “A Central Limit Theorem for the Length of the Longest Common Subsequences in Random Words”, [arXiv:1408.1559v6](https://arxiv.org/abs/1408.1559v6) (2023), §1, equation (1.4) at $p_1=p_2=1/2$.
