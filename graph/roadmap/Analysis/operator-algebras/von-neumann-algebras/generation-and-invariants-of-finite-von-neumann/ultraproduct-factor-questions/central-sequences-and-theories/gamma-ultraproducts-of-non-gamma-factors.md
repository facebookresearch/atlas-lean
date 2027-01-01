# Gamma ultraproducts of non-Gamma factors

**Problem 15, as posed.** Does there exist a sequence of separable non Gamma factors $N_i$ such that their ultraproduct $\prod_{i\to \mathcal{U}}N_i$ has Property Gamma?

Here the $N_i$ are II$_1$ factors with separable predual and may vary with $i$. Write $P$ for their [tracial ultraproduct](../tracial-ultraproduct-conventions.md) with respect to the normalized traces and a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$. No separability assumption is made on $P$.

## Literature status

**Open (source-reported).** Checked 2026-11-30. The v3 survey records this question as open. This is an attributed source status, not a proof that no later solution exists.

## Definitions and scope

Use [finite-set property Gamma](../property-gamma.md) as in [Gamma, McDuff and super McDuff properties](../central-sequence-properties.md), taking trace and $2$-norm in the algebra being tested. The question asks whether the following conditions can hold simultaneously:

- For each $i\in\mathbb N$ there are a finite set $F_i\subseteq N_i$ and a number $\varepsilon_i>0$ such that no trace-zero unitary $u\in N_i$ satisfies $\|ux-xu\|_2<\varepsilon_i$ for all $x\in F_i$. Both $|F_i|$ and $\varepsilon_i$ may depend on $i$.
- For every finite set $F\subseteq P$ and every $\varepsilon>0$ there is a trace-zero unitary $u\in P$ satisfying $\|ux-xu\|_2<\varepsilon$ for all $x\in F$.

## Depends on

- [Ultrafilters](../../../../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)
- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Finite-set property Gamma](../property-gamma.md)
- [Gamma, McDuff and super McDuff properties](../central-sequence-properties.md)

## Proof depends on

No solution is assumed by this question node. A selected resolution must supply its own proof prerequisites.

## Expansion

Give a separate definition of the tracial ultraproduct for varying factors, including the ideal of operator-norm-bounded sequences whose trace $2$-norm tends to zero along $\mathcal U$, the induced trace and the II$_1$ factor structure. Specify whether $\mathcal U$ is given in advance or chosen with the sequence.

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), Problem 15 (2026-08-25), [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/).

Discovery cross-reference: `AMR-153-0015` in [UnsolvedMath v1.8.0](https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82). Statement text is taken from the primary CC0 paper, not the dataset metadata.
