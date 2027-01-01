# Plug-in risk bound from pointwise regression tails

**Lemma (Audibert–Tsybakov, Lemma 3.1).** Let $d\ge1$ be an integer and let $P$ be a law of $(X,Y)\in\mathbb R^d\times\{0,1\}$ with feature marginal $P_X$ and regression function $\eta(x)=P(Y=1\mid X=x)$. For a measurable rule $g:\mathbb R^d\to\{0,1\}$, write $R(g)=P(g(X)\ne Y)$ for its misclassification risk. For a learned rule, evaluate this risk on an independent test pair conditional on the training sample. Assume that for some $\alpha\ge0$ and $C_0>0$,

$$
P_X\{0<|\eta(X)-1/2|\le t\}\le C_0t^\alpha\qquad(t>0).
$$

For each integer $n\ge1$, let $\widehat\eta_n$ be a regression estimator based on $n$ independent training pairs of law $P$. Denote their joint law, the $n$-fold product of $P$, by $P^{\otimes n}$. Suppose there are constants $C_1,C_2>0$ and positive numbers $a_n$ such that for every $n\ge1$ and $t>0$, for $P_X$-almost every $x$,

$$
P^{\otimes n}\{|\widehat\eta_n(x)-\eta(x)|\ge t\}\le C_1\exp(-C_2a_nt^2).
$$

For $\widehat g_n(x)=\mathbf 1\{\widehat\eta_n(x)\ge1/2\}$ and $g^*(x)=\mathbf 1\{\eta(x)\ge1/2\}$, the expected excess risk satisfies, for every $n\ge1$,

$$
\mathbb E[R(\widehat g_n)]-R(g^*)\le C a_n^{-(1+\alpha)/2},
$$

where the expectation is over the training sample and $C$ depends only on $\alpha,C_0,C_1,C_2$.

**Proof.** Put $u(x)=|\eta(x)-1/2|$ and $\delta=a_n^{-1/2}$. The excess-risk identity weights the probability of disagreement at $x$ by $2u(x)$. Thus $u=0$ contributes nothing, and the layer $0<u\le\delta$ contributes at most $2C_0\delta^{1+\alpha}$.

On $2^{j-1}\delta<u\le2^j\delta$ for $j\ge1$, disagreement requires $|\widehat\eta_n-\eta|\ge u$. Bound the pointwise disagreement probability using the tail at $2^{j-1}\delta$, and bound the layer mass using the margin condition at $2^j\delta$. The resulting contribution is at most

$$
2C_0C_1\delta^{1+\alpha}2^{j(1+\alpha)}\exp\bigl(-C_2 4^{j-1}\bigr).
$$

The sum over $j\ge1$ converges, leaving a constant times $\delta^{1+\alpha}$.

## Proof depends on

- [Binary excess risk as weighted disagreement](binary-excess-risk-identity.md)
- [Disagreement at the binary classification threshold](binary-threshold-disagreement.md)

## Sources

- J.-Y. Audibert and A. B. Tsybakov, *Fast learning rates for plug-in classifiers*, Annals of Statistics 35(2) (2007), Section 3, Lemma 3.1 and equations (3.1)–(3.2), pp. 614–615. <https://doi.org/10.1214/009053606000001217>
