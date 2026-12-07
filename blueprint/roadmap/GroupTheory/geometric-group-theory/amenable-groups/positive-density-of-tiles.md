# Interior tiles have positive density along a right Følner sequence

Let $G$ be a countable group with a [right Følner sequence](right-folner-sequences.md) $(F_n)$. Let $E\subseteq G$ be finite and nonempty and $T$ an [$E$-tiling](separated-covering-sets.md). Define

$$
T_n=\{t\in T:tE\subseteq F_n\}.
$$

There exist $\alpha>0$ and $n_0\in\mathbb N$ such that $|T_n|\ge\alpha|F_n|$ for every $n\ge n_0$.

## Proof sketch

Choose a finite covering shape $E'\supseteq E$ and put $T_n^+=\{t\in T:tE'\cap F_n\ne\varnothing\}$. Covering gives $|F_n|\le |T_n^+||E'|$. The difference $T_n^+\setminus T_n$ lies in the union of $F_ng^{-1}\setminus F_nh^{-1}$ for $g\in E'$ and $h\in E$. Right multiplication by $g$ shows each such difference has size $|F_n\setminus F_nh^{-1}g|$. The Følner condition and the finite union bound give $|T_n^+\setminus T_n|/|F_n|\to0$. Eventually $|T_n|/|F_n|\ge 1/(2|E'|)$.

## Expansion

Statement prerequisites:

- [Right Følner sequences](right-folner-sequences.md)
- [$E$-tilings of groups](separated-covering-sets.md)

Proof prerequisites:

None beyond the displayed finite union estimate and the Følner condition.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Lemma 5.15 and equation (5.16).
