# Extremal lower bound at the Hamming sampling orders

The following is a claim of the `openai/ten-proofs` development at revision `94bc0feb`. No public comparator or kernel check for this statement is cited here.

Let $W,\beta,\gamma$ be the certified entropy width, midpoint and exponent, and put $N_j=\lceil 3\cdot 2^{(1-\beta)j}\rceil$. There exist integers $m\ge4$ and $d>0$ with $dW/2>1$ such that, for the pair-layer graph $H$ of initial order $m$ and depth $d$,

$$
\operatorname{ex}(N_j;H)\ \ge\ N_j^{\gamma}
$$

for every sufficiently large natural number $j$. Here $\gamma=3/2+W/[8(1-\beta)]$ is fixed, as is $H$; only the host varies with $j$.

## Depends on

- [The entropy window for Hamming sampling](entropy-window.md)
- [Pair-layer graphs](../pair-layer-graphs.md)
- [Extremal number for one forbidden graph](../../extremal-number-for-one-forbidden-graph.md)

## Proof depends on

- [A dense sample avoiding one fixed pair-layer graph](dense-free-sample.md)
- [Padding for a graph without isolated vertices](../extremal-number-le-of-le-of-no-isolated.md)

## Sources

- [Vertex budget in exponential form](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L14680-L14694)
- [Ceiling and comparison with the retained vertex count](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18036-L18062)
- [No isolated vertices in the forbidden graph](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18019-L18034)
- [Padding and the extremal number](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18065-L18123)
- [Entropy lower estimate for the edge mean](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17696-L17704)
- [Edge entropy rate versus the power exponent](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18133-L18185)
- [Absorbing the constant and the polynomial factor](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18218-L18241)
- [Power bound for one fixed graph](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18310-L18328)
