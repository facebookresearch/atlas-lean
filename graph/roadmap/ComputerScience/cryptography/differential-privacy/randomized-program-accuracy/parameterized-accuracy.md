# Accuracy over an admissible region

Let $P_\epsilon$ have input set $\mathcal U$, output set $\mathcal V$, deterministic comparison algorithm $\det(P_\epsilon)$, input distance $d$ and input-indexed output distances $d'_u$. Let $I\subseteq\mathbb R_{\ge 0}$ be an interval with rational endpoints. An *admissible region* is a function

$$
\eta:I\times\mathcal U\longrightarrow\mathcal P\bigl(\mathbb R_{\ge 0}\times[0,1]\times\mathbb R_{\ge 0}\bigr),
$$

where $\mathcal P$ denotes the power set. Thus the allowed triples can depend on both the privacy budget and the input. At a specified input $u$, the accuracy specification is the predicate

$$
\forall\epsilon\in I,\quad \forall(\alpha,\beta,\gamma)\in\eta(\epsilon,u),\quad
P_\epsilon\text{ is }(\alpha,\beta,\gamma)\text{-accurate at }u,
$$

using [accuracy for a fixed triple](pointwise-accuracy.md). The all-inputs specification asks that this predicate hold for every $u\in\mathcal U$.

## Depends on

- [Accuracy at an input for a fixed tolerance triple](pointwise-accuracy.md)

## Proof depends on

## Sources

- G. Barthe, R. Chadha, P. Krogmeier, A. P. Sistla and M. Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), POPL 2021, §4, the definitions of the admissible region and the two decision problems immediately before Theorem 8 ([arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1)).
