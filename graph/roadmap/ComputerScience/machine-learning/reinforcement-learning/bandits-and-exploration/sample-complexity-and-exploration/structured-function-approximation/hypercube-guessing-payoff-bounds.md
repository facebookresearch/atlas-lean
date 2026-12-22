# Geometric bounds for the hypercube guessing payoff

For the hypercube guessing payoff with integers $p\ge 2$ and $K\ge 1$ and any allowed secret $w^\star$, the empty sequence $()$ satisfies

$$
\frac{11}{32}\le f_{w^\star}(())\le\frac{25}{32}.
$$

For every admissible sequence $s=(w_1,\ldots,w_k)$ with $1\le k\le K$, let $b=1$ if $\operatorname{dist}(w_k,w^\star)\ge p/4$ and $b=0$ otherwise. Then

$$
0<f_{w^\star}(s)\le\left(\frac{25}{32}\right)^{k+b}.
$$

## Depends on

- [Payoff for a sequence of hypercube guesses](hypercube-guessing-payoff.md)

## Proof depends on

None.

## Sources

- G. Weisz, Cs. Szepesvári, and A. György, "TensorPlan and the Few Actions Lower Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions", Algorithmic Learning Theory (ALT 2022), PMLR 167:1097–1137, arXiv:2110.02195v2, Section 4.2, Lemma 4.2, Eqs. (11)–(12).
