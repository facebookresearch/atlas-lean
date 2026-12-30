# Counting null polynomials of degree less than six modulo ninety

Let $R=\mathbb Z/90\mathbb Z$, and let $N$ be the set of polynomials in $R[x]$ that vanish at every element of $R$ and are either zero or have degree less than six. Then

$$|N|=30\cdot6^2\cdot2=2\,160.$$

## Proof

For $j\in\{1,2,3,4\}$, take $(\beta_j,\alpha_j)$ from the ordered list $((6,1),(5,3),(3,15),(2,45))$ and put $b_j(x)=\alpha_j\prod_{i=1}^{\beta_j}(x+i)$ in $R[x]$. These are the basic null polynomials: a product of $\beta_j$ consecutive integers is divisible by $\beta_j!$, and $90\mid\alpha_j\beta_j!$.

In the unique expansion of a null polynomial in the $b_j$, the coefficient polynomial multiplying $b_1$ is zero for a polynomial of degree less than six. The remaining coefficient polynomials are taken modulo $90/\alpha_j$ and have degrees strictly less than $\beta_{j-1}-\beta_j$. These bounds are $1$, $2$, and $1$ for $j=2,3,4$, respectively. Thus every element of $N$ has a unique expression

$$u b_2(x)+(v_0+v_1x)b_3(x)+w b_4(x),$$

where $u\in\mathbb Z/30\mathbb Z$, $v_0,v_1\in\mathbb Z/6\mathbb Z$, and $w\in\mathbb Z/2\mathbb Z$. The products are interpreted using integer lifts of the coefficients; changing a lift by $90/\alpha_j$ changes its product with $b_j$ by zero in $R[x]$. Conversely, every choice gives a null polynomial of degree at most five or the zero polynomial. The four independent coefficient choices give the stated count.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)

## Proof depends on

- [Factorial degrees and multipliers modulo ninety](modulus-ninety-factorial-data.md)
- [Consecutive-factor products attain the two least degrees for null polynomials](basic-null-polynomials.md)
- [Unique expansion of a null polynomial in the basic null polynomials](unique-expansion.md)

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.2, equation (6) and Example 6, pp. 7–8, for the basic null polynomials; Theorem 8, pp. 9–10, for the unique expansion and coefficient bounds; and §2.3, proof of Corollary 9, p. 10, for the degree-bounded null count.
