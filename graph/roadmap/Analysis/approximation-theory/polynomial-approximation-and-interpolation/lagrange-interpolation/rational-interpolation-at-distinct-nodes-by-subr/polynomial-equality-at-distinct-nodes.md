# Polynomial equality from agreement at distinct nodes

Let $R$ be an integral domain, let $I$ be a finite index set, and let $x_i \in R$ for $i\in I$ be pairwise distinct. Let $P,Q\in R[X]$, with the degree of the zero polynomial counted as zero. If $P(x_i)=Q(x_i)$ for every $i\in I$ and $\max(\deg P,\deg Q)<|I|$, then $P=Q$. The strict inequality rules out an empty index set.

Source: Mathlib, [`Polynomial.eq_of_natDegree_lt_card_of_eval_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L776 "Polynomial.eq_of_natDegree_lt_card_of_eval_eq").
