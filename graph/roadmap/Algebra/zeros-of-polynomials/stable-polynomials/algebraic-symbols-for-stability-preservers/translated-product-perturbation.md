# Small perturbations of a translated product preserve stability

**Lemma (Borcea–Brändén, Lemma 3.1).** Let $n\ge 1$, let $\kappa_1,\ldots,\kappa_n$ be nonnegative integers, and write $z=(z_1,\ldots,z_n)$. Let $f\in\mathbb C[z_1,\ldots,z_n]$ have degree at most $\kappa_j$ in each $z_j$. Put $H=\{u\in\mathbb C:\operatorname{Im}u>0\}$ and fix $W=(W_1,\ldots,W_n)\in H^n$. There is a real number $\epsilon_0>0$ such that for every real $0<\epsilon<\epsilon_0$ the polynomial

$$\prod_{j=1}^n(z_j+W_j)^{\kappa_j}+\epsilon f(z)$$

has no zeros on $H^n$.

Write $A_W(z)=\prod_{j=1}^n(z_j+W_j)^{\kappa_j}$. The number $\epsilon_0$ can be chosen so that also

$$\frac{|f(z)|}{|A_W(z)|}<\frac{1}{\epsilon_0}\qquad\text{whenever }\operatorname{Im}z_j\ge0\text{ for all }j,$$

and then the polynomial has no zero on this closed product of half-planes either.

## Proof

On the closed upper half-plane in each variable, $|z_j+W_j|\ge\operatorname{Im}W_j>0$. Expand $f$ in monomials in the translated variables $z_j+W_j$. After dividing by the translated product, every exponent is nonpositive, so the quotient is uniformly bounded on that region. Choose $\epsilon_0$ so that the absolute value of $\epsilon$ times the quotient is less than one whenever $0<\epsilon<\epsilon_0$. The perturbed product cannot vanish there.
Because the quotient is bounded, $\epsilon_0$ may also be taken so small that the absolute value of the quotient is less than $1/\epsilon_0$ on the whole region.

## Depends on

- [Stable polynomials](../is-stable.md), for the nonvanishing condition on $H^n$.

## Sources

- Julius Borcea and Petter Brändén, [*The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving stability*](https://doi.org/10.1007/s00222-009-0189-3), *Inventiones Mathematicae* **177** (2009), no. 3, 541–569. [arXiv:0809.0401v3](https://arxiv.org/pdf/0809.0401v3), §3, Lemma 3.1 and its proof, p. 12.
