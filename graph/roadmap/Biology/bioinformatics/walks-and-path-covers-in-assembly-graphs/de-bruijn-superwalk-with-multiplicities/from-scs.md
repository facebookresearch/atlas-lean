# The CSM instance of a binary SCS instance

A Shortest Common Superstring instance
$(k, R, K)$ (alphabet size $k$, strings $R$, length bound $K$) with $k = 2$, binary strings and
$K > 0$ is mapped to the CSM instance with strings $T(x)$ ($x \in R$) and multiplicities
$l_0 = l_1 = 3 \min(K, N)$ in unary, where $N$ is the total length of the strings of $R$; every
other instance is mapped to the instance with no strings and no multiplicities.

## Sources

- E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard", BMC Bioinformatics 14 (Suppl 5) (2013), S7, proof of Theorem 1 ($S_k = T(S'_k)$ and $l_0 = l_1 = 3l'$, here with $l' = \min(K, N)$).
