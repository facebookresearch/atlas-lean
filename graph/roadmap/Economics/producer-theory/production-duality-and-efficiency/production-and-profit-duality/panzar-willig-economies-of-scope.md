# Panzar-Willig economies of scope theorem

Economies of scope arise when an input is shared across product lines like a quasi-public good. Moreover, multiproduct scale economies are a weighted average of product-specific scale economies divided by one minus the degree of scope economies, which inflates the average only when that degree is positive.

**Setting.** Let $C$ be a multiproduct cost function with $C(0)=0$, twice differentiable away from $0$, and $y\in\mathbb{R}^m_{++}$. For a nontrivial partition $\{T,N\setminus T\}$ define the incremental cost $IC_T(y)=C(y)-C(y_{N\setminus T})$, product-specific scale economies $S_T(y)=IC_T(y)/\sum_{i\in T}y_iC_i(y)$, and the degree of scope economies $SC_T(y)=[C(y_T)+C(y_{N\setminus T})-C(y)]/C(y)$, with $C_i=\partial C/\partial y_i$.

**Theorem (Panzar and Willig 1981).**

1. Suppose $C(y)>0$, both group marginal-cost totals are positive, and $1-SC_T(y)\ne0$. With $\alpha_T=\sum_{i\in T}y_iC_i/\sum_iy_iC_i$, the multiproduct scale degree $S(y)=C(y)/\sum_iy_iC_i(y)$ satisfies

    $$
    S(y)=\frac{\alpha_TS_T(y)+(1-\alpha_T)S_{N\setminus T}(y)}{1-SC_T(y)}.
    $$

2. If stand-alone production in each line requires the same strictly positive outlay for a quasi-public input, joint production pays that outlay only once, and remaining costs are additive across lines, then $SC_T(y)>0$.

## Expansion

- Write $C(y)=IC_T+IC_{N\setminus T}+[C(y_T)+C(y_{N\setminus T})-C(y)]$ after expanding the incremental costs.
- Substitute the definitions of $S_T$, $S_{N\setminus T}$ and $SC_T$ and divide by $\sum_iy_iC_i$ to obtain the weighted-average identity.
- For (2), the shared input's cost is counted twice in stand-alone production but once jointly, making the scope gap positive.

## Depends on

- [Multiproduct cost concepts](multiproduct-cost-concepts.md)

## Proof depends on

- [Multiproduct cost concepts](multiproduct-cost-concepts.md)

## Sources

- Panzar and Willig (1981), Economies of scope, American Economic Review 71(2), 268-272 (cited from the original journal; no verified DOI).
- Related verified record by the same authors: Panzar and Willig (1977), Economies of scale in multi-output production, Quarterly Journal of Economics 91(3), 481-493: [doi:10.2307/1885979](https://doi.org/10.2307/1885979)
