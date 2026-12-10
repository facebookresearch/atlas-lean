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

## Expansion

Derive the bound from the Efron–Stein inequality, as in Steele (1986).

## Sources

- J. Michael Steele, “An Efron–Stein Inequality for Nonsymmetric Statistics”, *The Annals of Statistics* (1986), <https://repository.upenn.edu/entities/publication/19ff7ab0-0ee2-47a7-9ea2-b499cd921ae2>.
- Christian Houdré and Ümit Işlak, “A Central Limit Theorem for the Length of the Longest Common Subsequences in Random Words”, *Electron. J. Probab.* 28 (2023), 1–24, <https://doi.org/10.1214/22-EJP894>; author copy [arXiv:1408.1559v6](https://arxiv.org/abs/1408.1559v6), §1, equation (1.4) (Steele's bound) at $p_1=p_2=1/2$.
