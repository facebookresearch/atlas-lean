# Payoff for a sequence of hypercube guesses

Let $p\ge 2$ and $K\ge 1$ be integers. Write $W=\{-1,1\}^p$ and let $\mathbf 1\in W$ have every coordinate equal to $1$. For $u,v\in W$, let $\operatorname{dist}(u,v)$ be the number of indices $j\in\{1,\ldots,p\}$ with $u_j\ne v_j$. A secret $w^\star\in W$ is allowed if $p/4\le\operatorname{dist}(\mathbf 1,w^\star)\le 3p/4$. For an integer $0\le k\le K$, a sequence $s=(w_1,\ldots,w_k)$ of corners is admissible if, with $w_0=\mathbf 1$, every $i\in\{1,\ldots,k\}$ satisfies $\operatorname{dist}(w_{i-1},w_i)\ge p/4$. The payoff for an allowed secret and an admissible sequence is

$$
f_{w^\star}(s)=\left(\prod_{i=1}^k g_p(\operatorname{dist}(w_{i-1},w_i))\right)g_p(\operatorname{dist}(w_k,w^\star)),\qquad g_p(x)=1-\frac{x}{p}+\frac{x(x-1)}{2p^2}.
$$

For the empty sequence the product is $1$ and the last corner in the formula is $w_0=\mathbf 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Weisz, Cs. Szepesvári, and A. György, "TensorPlan and the Few Actions Lower Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions", Algorithmic Learning Theory (ALT 2022), PMLR 167:1097–1137, arXiv:2110.02195v2, Section 4.2, Eqs. (8)–(9) and the payoff formula immediately following Eq. (9).
