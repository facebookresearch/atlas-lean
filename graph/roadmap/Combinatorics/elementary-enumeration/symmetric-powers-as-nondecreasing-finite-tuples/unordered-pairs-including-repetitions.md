# Unordered pairs with repetition from a finite set

Let $I$ be a finite set of size $r$. Write $\operatorname{Sym}^2(I)$ for the set of classes of pairs $(i,j)\in I\times I$ under interchange of the two entries. Then

$$
\left|\operatorname{Sym}^2(I)\right|=\binom{r+1}{2}.
$$

Pairs with equal entries are included. The binomial coefficient counts two-element subsets of an $(r+1)$-element set and is zero when $r=0$.

## Sources

- Mathlib: [Sym2.card](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Sym/Card.lean#L161 "Sym2.card").
