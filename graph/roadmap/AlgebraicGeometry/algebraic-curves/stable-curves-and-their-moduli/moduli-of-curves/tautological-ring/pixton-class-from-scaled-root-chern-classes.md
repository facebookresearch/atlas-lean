# Pixton's class as a constant term of scaled root Chern classes

Fix integers $g,n,d\geq0$ with $2g-2+n>0$, and fix $A=(a_1,\ldots,a_n)\in\mathbb Z^n$ with $\sum_i a_i=0$. For a positive integer $r$, let $\pi$ and $\mathcal L$ be the universal curve and root on the untwisted root stack $\overline{\mathcal M}_{g;A}^{r,0}$, and let $\rho_{r,A}$ be the forgetting morphism to $\overline{\mathcal M}_{g,n}$. Write $c_d(-R\pi_*\mathcal L)$ for the degree-$d$ Chern class of the negative of the derived pushforward in $K$-theory. Write $P_g^{d,r}(A)$ for the codimension-$d$ part of the untwisted Pixton weighted graph class, using integer representatives in $\{0,\ldots,r-1\}$ and dividing each graph sum by its automorphism order and by $r^{h^1(\Gamma)}$, where $h^1(\Gamma)$ is the graph's first Betti number.

The two classes

$$
\widehat c_d(r,A)=r^{2d-2g+1}(\rho_{r,A})_*c_d(-R\pi_*\mathcal L),\qquad 2^{-d}P_g^{d,r}(A)
$$

lie in $R^d(\overline{\mathcal M}_{g,n})$ and are polynomial in $r$ for all sufficiently large integers $r$. Their constant terms agree, including for $d=0$. Constant term means the coefficient $[r^0]$ of the polynomial that agrees with the class for all sufficiently large $r$.

## Depends on

- [Moduli of untwisted roots on stable pointed curves](untwisted-roots-on-stable-pointed-curves.md)
- [The tautological ring $R^*(\overline{\mathcal M}_{g,n})$](tautological-ring-of-mbar-gn.md)
- [Weighted Graph Class](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)

## Proof depends on

- [Polynomiality of Pixton's weighting sums](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-polynomiality.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal M}_{g,n}$](psi-classes-on-mbar-gn.md)

## Proof

Use the pushed-forward form of Chiodo's Chern class formula (Corollary 4 in the source). For a graph $\Gamma$, its prefactor contains $r^{2g-1-h^1(\Gamma)}$. An occurrence of the Bernoulli polynomial $B_{m+1}$ in that formula counts for codimension $m\geq1$ and brings a denominator of at most $r^{m+1}$. For an edge this count includes the gluing codimension, which restores the degree removed by dividing the edge series by the sum of the two branch cotangent classes. A codimension-$d$ term using $q$ Bernoulli factors therefore brings a pole of order at most $d+q\leq2d$. The weighting sum contributes a factor $r^{h^1(\Gamma)}$ by polynomiality and divisibility. Together these bounds give the scaling $r^{2d-2g+1}$ that makes the pushforward polynomial.

Only the terms with $q=d$ and the quadratic part of $B_2(x)=x^2-x+1/6$ can contribute to the constant term after scaling. They give a factor $1/2$ per occurrence; the vertex term contributes no quadratic part because the twist is zero. For an edge with half-edges $h,h'$, replacing $w(h)^2$ by $-w(h)w(h')$ changes the polynomial numerator by a multiple of $r$, since the representatives satisfy $w(h)+w(h')\equiv0\pmod r$. Such a change contributes only positive powers of $r$ after the same weighting-sum divisibility and scaling. The remaining leg and edge factors are exactly those of the untwisted Pixton class, with the overall factor $2^{-d}$.

## Sources

- F. Janda, R. Pandharipande, A. Pixton, and D. Zvonkine, [*Double ramification cycles on the moduli spaces of curves*](https://pmihes.centre-mersenne.org/articles/10.1007/s10240-017-0088-x/), Publ. Math. IHÉS 125 (2017), 221–266, §1.3, Proposition 4 and Corollary 4, and §1.4, Propositions 3″ and 5, specialized to twist $k=0$ ([open PDF](https://arxiv.org/pdf/1602.04705), pp. 24–29).
