# Extended formulations

Let $K$ be a linearly ordered field and let $P\subseteq K^d$. An **extended formulation** of $P$ consists of finitely many inequalities and equations

$$
Ex+Fy\le g,
\qquad
E'x+F'y=g',
$$

in the original variables $x\in K^d$ and auxiliary variables $y\in K^q$, such that

$$
x\in P
\quad\Longleftrightarrow\quad
\text{there exists }y\in K^q\text{ satisfying both systems}.
$$

Its size is the number of inequality rows. Equation rows and auxiliary variables are not counted. Any of the auxiliary, inequality, or equation dimensions may be zero, and the lifted feasible set is not required to be bounded.

## Remarks

The source's claims beyond the statement above. In §3 of Fiorini, Massar, Pokutta, Tiwary and de Wolf, the [extension complexity](extension-complexity.md) of a polytope is the least number of inequalities over all its extended formulations; its [finite upper bounds](extension-complexity-le-iff.md) and [infinite case](extension-complexity-eq-top-iff.md) have separate pages. For an inequality description $Ax\le b$ and listed vertices $v_j$, row $i$ at vertex $j$ has slack $b_i-A_i v_j$, and these numbers form the [slack matrix](slack-matrix.md) (§3); see also the [slack-entry formula](slack-matrix-apply.md) and [nonnegativity at feasible points](slack-matrix-nonneg.md).

## Sources

- S. Fiorini, S. Massar, S. Pokutta, H. R. Tiwary and R. de Wolf, "Exponential lower bounds for polytopes in combinatorial optimization", *Journal of the ACM* 62(2) (2015), Article 17, §1.1 and §3.
- M. Yannakakis, "Expressing combinatorial optimization problems by linear programs", *Journal of Computer and System Sciences* 43(3) (1991), 441–466.
