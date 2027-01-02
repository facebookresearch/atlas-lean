# Neighbor addressing in an identity-indexed process array

**Definition (Esparza, Section 1, p. 2).** For a positive integer $N$, let $I_N = \{1,\dots,N\}$ be the set of positions in a linear array. The neighbor structure on $I_N$ consists of two partial maps $\mathrm{right}_N,\mathrm{left}_N : I_N \rightharpoonup I_N$:

- $\mathrm{right}_N(i)$ is defined exactly when $i < N$, and then equals $i+1$.
- $\mathrm{left}_N(i)$ is defined exactly when $i > 1$, and then equals $i-1$.

## Sources

- Javier Esparza, “Keeping a Crowd Safe: On the Complexity of Parameterized Verification,” *STACS 2014*, LIPIcs 25, pp. 1–10, [doi:10.4230/LIPIcs.STACS.2014.1](https://doi.org/10.4230/LIPIcs.STACS.2014.1), Section 1, p. 2, paragraph immediately after the undecidability sketch (left and right neighbors in an array, the identity range, and the guarded right-neighbor address).
