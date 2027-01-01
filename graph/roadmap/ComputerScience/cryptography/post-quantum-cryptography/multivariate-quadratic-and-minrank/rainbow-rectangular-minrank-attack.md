# Rectangular MinRank attack on two-layer Rainbow

Let $\mathcal P$ be a homogeneous two-layer Rainbow public map with parameters $(q,v_1,o_1,o_2)$, $n=v_1+o_1+o_2$, $m=o_1+o_2$, and secret flag $\mathcal O_2\subset\mathcal O_1$, $W$ as on the page on [the two-layer map](rainbow-two-layer-central-map.md). Write $\mathcal P'(x,\cdot):\mathbb F_q^n\to\mathbb F_q^m$ for the differential (polar) map at $x$, an $m\times n$ matrix over $\mathbb F_q$ depending linearly on $x$.

1. For every $x\in\mathcal O_2$ the image of $\mathcal P'(x,\cdot)$ lies in $W$, because the first $o_1$ central polynomials do not involve the last $o_2$ variables; hence $\operatorname{rank}\mathcal P'(x,\cdot)\le o_2$.
2. Therefore the search for a nonzero $x\in\mathbb F_q^n$ whose differential matrix has rank at most $o_2$ is an instance of the rectangular problem $\mathrm{MinRank}(q,m,n,n,o_2)$, with the $n$ matrices of the linear map $x\mapsto\mathcal P'(x,\cdot)$ as its input, and every nonzero $x\in\mathcal O_2$ is a solution of it. This instance is amenable to the Support-Minors modeling; the cost of solving it that way is not stated here.

## Depends on

- [Two-layer Rainbow public map and its secret subspace flag](rainbow-two-layer-central-map.md)
- [Polar differential matrix of a quadratic map](polar-differential-matrix-of-quadratic-map.md)
- [The MinRank problem over a finite field](minrank-problem.md)
- [Support-Minors algebraic modeling of MinRank](support-minors-minrank-modeling.md)

## Proof depends on

- [Two-layer Rainbow public map and its secret subspace flag](rainbow-two-layer-central-map.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)

## Expansion

A good expansion checks both parts against Section 7 of the source cited below and gives pages to:

- part 1: the differential of $S\circ\mathcal F\circ T$ at $x$ is $S$ composed with the differential of $\mathcal F$ at $Tx$ and with $T$, and the first $o_1$ components of the differential of $\mathcal F$ vanish at points supported on the last $o_2$ coordinates;
- part 2: the matrices of the instance, the matrix of $y\mapsto\mathcal P'(e_i,y)$ for each basis vector $e_i$, and the condition $o_2<\min(m,n)$ of the MinRank problem;
- the cost of solving the instance with the Support-Minors modeling, as the source states it, with the two refinements of the source: fixing $o_2-1$ coordinates of
  $x$, which leaves $n-o_2+1$ matrices, and adding the equations $\mathcal P(x)=0$.

## Sources

- W. Beullens, "Improved Cryptanalysis of UOV and Rainbow", *EUROCRYPT 2021*, LNCS 12696, Springer, 2021, Section 7 ([DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)) (not read; unverified).
