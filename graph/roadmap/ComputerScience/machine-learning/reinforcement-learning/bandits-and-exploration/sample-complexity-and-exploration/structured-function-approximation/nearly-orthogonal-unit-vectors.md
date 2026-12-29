# Many nearly orthogonal unit vectors

Let $k\ge1$ and $n\ge1$ be integers and let $\gamma>0$ satisfy $n\ge\frac4{\gamma^2}\log k$. Then there are $k$ unit vectors $v_1,\dots,v_k\in\mathbb R^n$ with

$$
|\langle v_a,v_b\rangle|<\gamma\qquad\text{for all }a\ne b .
$$

They can be chosen with all coordinates equal to $\pm1/\sqrt n$. So $\mathbb R^n$ contains $e^{\gamma^2n/4}$ unit vectors, up to rounding, whose pairwise inner products are less than $\gamma$ in absolute value.

## Depends on

None.

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Expansion

A good expansion draws the signs of the coordinates independently and uniformly and takes a union bound over the pairs.

## Related topics

- [Exponential superposition capacity of almost-orthogonal frames](../../../../transformers-and-language-models/mechanistic-interpretability/exponential-superposition-capacity-via-jl.md): the same count with an unspecified constant, through the Johnson–Lindenstrauss lemma. Here the constant is $\frac14$, and the vectors are explicit up to signs.

## Sources

- G. Weisz, P. Amortila and Cs. Szepesvári, "Exponential Lower Bounds for Planning in MDPs With Linearly-Realizable Optimal Action-Value Functions", Algorithmic Learning Theory (ALT 2021), PMLR 132:1237–1264; numbers from arXiv:2010.01374v2, <https://arxiv.org/abs/2010.01374v2>, Lemma 12, with the hypothesis $n\ge8\log k/\gamma^2$ and the bound $\le\gamma$ (not read; unverified). The form given here and its proof are derived here.
