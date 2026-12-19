# Discriminant factorization for reciprocal polynomials

**Lemma 2.1 (Anderson–Bertelli–O’Dorney).** Let $n\ge 1$ and let $f\in\mathbb Z[X]$ be a separable reciprocal polynomial of degree $2n$. Let $g\in\mathbb Z[U]$ be the degree-$n$ polynomial determined by $f(X)=X^n g(X+X^{-1})$. Then, without assuming that either polynomial is monic,

$$\operatorname{disc}(f)=g(2)g(-2)\operatorname{disc}(g)^2.$$

Here the polynomial discriminant of a degree-$m$ polynomial with leading coefficient $a$ and roots $r_1,\ldots,r_m$ is $a^{2m-2}\prod_{i<j}(r_i-r_j)^2$.

## Depends on

- [Reciprocal polynomial](../../../../../Algebra/polynomials/reciprocal-0-1-polynomials/is-reciprocal-poly.md) gives the symmetry of $f$. In the change of variables above, the pair $\{\alpha_i,\alpha_i^{-1}\}$ corresponds to the root $\beta_i=\alpha_i+\alpha_i^{-1}$ of $g$ (§2, pp. 5–6).

## Proof depends on

- In the proof of Lemma 2.1, the squared difference within pair $i$ is $\beta_i^2-4$. For $i<j$, the product of the four squared differences joining the two pairs is $(\beta_i-\beta_j)^4$.
- With $a$ the common leading coefficient, evaluating $g$ at $2$ and $-2$ gives $g(2)g(-2)=a^2\prod_i(\beta_i^2-4)$. The factor $a^{4n-4}\prod_{i<j}(\beta_i-\beta_j)^4$ is $\operatorname{disc}(g)^2$. Together these factors account for the leading-coefficient power $a^{4n-2}$ and all squared root differences in $\operatorname{disc}(f)$ (Lemma 2.1, proof).

## Sources

- Theresa C. Anderson, Adam Bertelli and Evan M. O’Dorney, *Galois groups of reciprocal polynomials and the van der Waerden–Bhargava theorem*, *Algebra Number Theory* **20** (2026), no. 3, 603–628. DOI: `10.2140/ant.2026.20.603`. [arXiv:2406.18970v2](https://arxiv.org/pdf/2406.18970v2), §2, reciprocal change of variables, pp. 5–6, and Lemma 2.1 and its proof, p. 6.
