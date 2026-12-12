# When squaring preserves a single spectral coordinate

Let $\mu$ be a finite positive Borel measure on $\mathbb R$ and $q(x)=x^2$. Push forward the restrictions of $\mu$ to $[0,\infty)$ and $(-\infty,0)$ by $q$, obtaining measures $\nu_+$ and $\nu_-$ on $[0,\infty)$. Put $\nu=\nu_++\nu_-$. Then the isometry

$$
J:L^2(\nu)\longrightarrow L^2(\mu),\qquad Jg(x)=g(x^2),
$$

is onto **if and only if** $\nu_+$ and $\nu_-$ are mutually singular. In general the unitary spectral coordinates for multiplication by $x^2$ are a pair of functions in $L^2(\nu_+)\oplus L^2(\nu_-)$, not two unrestricted copies of $L^2(\nu)$. The first branch includes any atom at zero; the second has none. In the pair of coordinates the operator multiplies both functions by the variable $y$, on their maximal multiplication domains.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): all spaces use complex-valued square-integrable classes; values outside the support of a branch do not specify additional coordinates.
- [Mutually singular vector measures](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/mutually-singular-measures/mutually-singular.md): for the positive measures in the statement this means that a measurable set carries $\nu_+$ and its complement carries $\nu_-$.

## Proof depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md): for $h\in L^2(\mu)$ take the pair $h(\sqrt y),h(-\sqrt y)$, giving the second component arbitrary value at zero. By definition of pushforward the integral of a nonnegative simple function against a branch measure is its pullback integral on that half-line; monotone convergence extends this to squared moduli. Thus the sum of the squared branch norms equals $\|h\|^2$. Conversely any pair $h_+,h_-$ reconstructs $h(x)=h_+(x^2)$ for $x\ge0$ and $h(x)=h_-(x^2)$ otherwise; the same norm identity verifies this is well defined on classes.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../separable-unbounded-spectral-multiplication.md): in the pair of coordinates, testing whether $x^2h$ is square integrable amounts to testing whether both $yh_+$ and $yh_-$ are square integrable. The pullback $Jg$ corresponds to the pair $(g,g)$ with each occurrence interpreted in its own branch measure. The norm identity makes $J$ an isometry. If $J$ is onto there is such a $g$ realizing the pair $(1,0)$, which is square integrable by finiteness. The set $\{\operatorname{Re}g>1/2\}$ then separates the two measures. Conversely, given a separating set $D$, use measurable representatives and set $g=h_+$ on $D$ and $g=h_-$ elsewhere. This realizes every pair, with its squared norm equal to the sum of the branch norms. For example a measure supported at zero has just the first branch, while equal positive atoms at $-1,1$ give two independent values over $y=1$ and the pullback imposes equality of those values.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=125), AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.64), (3.67)–(3.71), Lemma 3.10 and the squaring example immediately following it, printed p. 113. The pushforward formula and the warning about surjectivity are stated there. The separate branch measures, mutual-singularity criterion and treatment of the atom at zero are deductions that make the example valid for arbitrary finite positive measures.
