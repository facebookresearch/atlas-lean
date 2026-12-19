# The polydegree ideal condition

Fix integers $d\ge 2$ and $e\ge 1$, and work in $R_e=\mathbb Q[x_1,\ldots,x_e]$. For a tuple $\mathbf m=(m_1,\ldots,m_e)$ of nonnegative integers, write $|\mathbf m|=\sum_{r=1}^e m_r$, $w(\mathbf m)=\sum_{r=1}^e r m_r$, and $x^{\mathbf m}=\prod_{r=1}^e x_r^{m_r}$. For a positive integer $n$, set

$$
g_{n,e}=\frac{1}{n+1}\sum_{w(\mathbf m)=n}(-1)^{|\mathbf m|}\binom{n+|\mathbf m|}{m_1,\ldots,m_e,n}x^{\mathbf m},
$$

where the coefficient in parentheses is a multinomial coefficient. For row indices $0\le i\le e-1$ and column indices $d-1\le j\le d+e-2$, set

$$
\alpha_{i,j,e}=\sum_{w(\mathbf m)=j-i}(-1)^{|\mathbf m|}\binom{|\mathbf m|+j+2}{m_1,\ldots,m_e,j+2}x^{\mathbf m}.
$$

Let $a_{d,e}$ be the determinant of this $e\times e$ matrix, with rows and columns in increasing index order. Write $I_{d,e}=(g_{d,e},\ldots,g_{d+e-1,e})$ and $J_{d,e}=(g_{d,e},\ldots,g_{d+e-2,e})$, with $J_{d,1}=(0)$.

**Definition (Lewis–Perry–Straub, §1.1).** The condition $\operatorname{PIC}(d,e)$ holds if $\sqrt{I_{d,e}}$ is a maximal ideal of $R_e$ and $a_{d,e}\notin\sqrt{J_{d,e}}$.

## Depends on

- [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md) gives the meaning of both radical conditions.
- [Maximal ideal of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md) gives the condition required of the full-list radical.

## Sources

- Drew Lewis, Kaitlyn Perry and Armin Straub, [*An algorithmic approach to the Polydegree Conjecture for plane polynomial automorphisms*](https://doi.org/10.1016/j.jpaa.2019.04.002), *J. Pure Appl. Algebra* **223** (2019), no. 12, 5346–5359. [arXiv:1809.09681v1](https://arxiv.org/pdf/1809.09681v1), §1.1, pp. 2–3: the formula for $g_{n,e}$, equation (1), the determinant $a_{d,e}$, and the Polydegree Ideal Conjecture.
