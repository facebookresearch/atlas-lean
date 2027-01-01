# A common Pfister factor forces a nonzero common residue value

**Lemma (Chapman–Tignol, proof of Proposition 3, pp. 2–3, specialized to two variables).** Let $x,y$ be algebraically independent over $\mathbb C$ and put $F=\mathbb C(x,y)$. For $a,b\in F^\times$, write $P(a,b)=\langle1,-a,-b,ab\rangle$ for the symmetric bilinear form with those diagonal entries. Let $\varphi_0,\varphi_1,\varphi_2,\varphi_3$ be $P(x,y)$, $P(x,y+1)$, $P(y,x+1)$ and $P(y,xy+1)$, respectively. For each $i\in\{0,1,2,3\}$ let $q_i$ be the restriction of $\varphi_i$ to its last three coordinates, so $\varphi_i=\langle1\rangle\perp q_i$.

Extend the $2$-adic valuation on $\mathbb Q$ to a valuation on $\mathbb C$ with residue field $k$, and let $v$ be its Gauss extension to $F$: a nonzero polynomial has the minimum valuation of its nonzero coefficients, and a fraction has the valuation of its numerator minus that of its denominator. Thus $v(x)=v(y)=0$, and the valuation ring $\mathcal O$ of $v$ has residue field $K=k(\bar x,\bar y)$, where the residues $\bar x,\bar y$ are algebraically independent over $k$. Both $k$ and $K$ have characteristic two. The displayed diagonal coefficients are units in $\mathcal O$: the parameters $x,y,x+1,y+1,xy+1$ have nonzero residues. Write $\bar q_i$ for the form obtained by reducing the coefficients of $q_i$ in $K$.

Suppose the four forms have a common one-fold Pfister factor $\langle1,-a\rangle$ for some $a\in F^\times$. This means that for each $i$ there is a $b_i\in F^\times$ such that $\varphi_i$ is isometric to the tensor product $\langle1,-a\rangle\otimes\langle1,-b_i\rangle=P(a,b_i)$. Then there are vectors $w_i\in K^3$ and a single $\beta\in K^\times$ such that $\bar q_i(w_i,w_i)=\beta$ for every $i$.

## Proof

Cancel the common summand $\langle1\rangle$ in $\langle1\rangle\perp q_i\cong\langle1\rangle\perp\langle-a,-b_i,ab_i\rangle$ by Witt cancellation over the characteristic-zero field $F$. Hence $q_i$ represents $-a$: there is a vector $t_i\in F^3$ with $q_i(t_i,t_i)=-a$. Divide all coordinates of the four vectors by one nonzero coordinate of least valuation. This scales all four values by the same square and leaves all coordinates in $\mathcal O$, with at least one unit coordinate. Reducing gives vectors $w_i\in K^3$, at least one nonzero, with all four values $\bar q_i(w_i,w_i)$ equal.

The elements $1,\bar x,\bar y,\bar x\bar y$ are linearly independent over $K^2$: multiply a putative relation by a common square denominator. In characteristic two the resulting squared polynomial multipliers have only even exponents in each variable, so the four summands have disjoint exponent parities. Algebraic independence forces each summand to vanish. The full residue forms are precisely those of [No common one-fold factor for the four residue Pfister forms](no-common-residue-pfister-factor.md) with parameters $\bar x,\bar y$. That lemma gives anisotropy, which passes to their restrictions $\bar q_i$. The nonzero reduced vector therefore has nonzero value, so the common residue value is nonzero.

## Depends on

- [Residue field of a local ring](../../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) describes the coefficient reduction in the valuation ring.

## Proof depends on

- [No common one-fold factor for the four residue Pfister forms](no-common-residue-pfister-factor.md) supplies anisotropy after reduction, with the two residue indeterminates as parameters.

## Sources

- Adam Chapman and Jean-Pierre Tignol, *Linkage of Pfister forms over $\mathbb C(x_1,\ldots,x_n)$*, Annals of K-Theory **4** (2019), no. 3, 521–524, DOI `10.2140/akt.2019.4.521`. [arXiv:1903.02776v1](https://arxiv.org/abs/1903.02776v1), proof of Proposition 3: the Gauss valuation, residue forms, and pure-subform equations on p. 2; common scaling and the nonzero residue value on p. 3.
