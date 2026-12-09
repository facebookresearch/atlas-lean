# A dense sample avoiding one fixed pair-layer graph

There are integers $m\ge4$ and $d>0$ with $dW/2>1$ such that for every sufficiently large $j$ some retained set $S$ satisfies all three conditions at once:

- $G_{j,r_j}(S)$ contains no copy of the pair-layer graph of initial order $m$ and depth $d$;
- $|S|<3p_j2^j$;
- $G_{j,r_j}(S)$ has at least $\mu_j/2$ edges, where $\mu_j$ is the expected number of retained edges at radius $r_j=\lfloor\tau j\rfloor$.

The set $S$ may depend on $j$; the forbidden graph does not.

## Depends on

- [The entropy window for Hamming sampling](entropy-window.md)
- [Pair-layer graphs](../pair-layer-graphs.md)
- [The retained bipartite Hamming host](retained-host.md)

## Proof depends on

- [Excluding a pair-layer copy from the retained host](layer-exclusion.md)
- [Vertex and edge tails under two-sided sampling](sampling-tails.md)

## Proof sketch

Choose $m,d$ before sampling. For each parent layer of size $k$, these parameters make the empirical error less than $s$ and give $k+3\log_2(\binom{k}{2}+1)-s\binom{k}{2}<-1$. The probability of a forbidden low-entropy array anywhere on the two sides and $d$ layers is at most $2d\,2^{-j}$. Add the vertex upper-tail and edge lower-tail bounds to this probability. The sum tends to zero, so for all large $j$ a single sample avoids all three failures. Layer exclusion makes this sample copy-free.

## Sources

- [Choice of fixed parameters for the actual layers](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15789-L15815)
- [Union bound over sides and layers](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15678-L15699)
- [Failure bound and its limit](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17790-L17830)
- [Joint failure event and its estimate](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17832-L17859)
- [Union of the three failures](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17899-L17913)
- [Existence of a common retained set](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17939-L18007)
