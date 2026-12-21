# Primitive decomposition of cohomology under hard Lefschetz

Let $\mathcal A$ be an abelian category, let $D^b(\mathcal A)$ be its bounded derived category,
the full subcategory of the derived category formed by the bounded complexes, and let $X$ be an
object of $D^b(\mathcal A)$ with cohomology objects $H^j(X)$. Let $n$ be an integer and
$u : X \to X[2]$ a morphism whose iterates induce isomorphisms $u^i : H^{n-i}(X) \to H^{n+i}(X)$
for every integer $i \ge 0$. For $i \ge 0$, the primitive part ${}_0H^{n-i}(X)$ of $H^{n-i}(X)$ is
the kernel of $u^{i+1} : H^{n-i}(X) \to H^{n+i+2}(X)$. Then for every $i \ge 0$ the two morphisms

$$\bigoplus_{k \ge 0} u^k : \bigoplus_{k \ge 0} {}_0H^{n-i-2k}(X) \to H^{n-i}(X),$$

$$\bigoplus_{k \ge 0} u^{k+i} : \bigoplus_{k \ge 0} {}_0H^{n-i-2k}(X) \to H^{n+i}(X)$$

are isomorphisms.

## Depends on

- [The derived category of an abelian category](../../homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md),
  for $D^b(\mathcal A)$, a full subcategory of the derived category

## Sources

- P. Deligne, *Théorème de Lefschetz et critères de dégénérescence de suites spectrales*,
  Publ. Math. IHÉS 35 (1968), 107–126, <https://doi.org/10.1007/BF02698925>: (1.6), p. 108,
  stated in the proof of Théorème (1.5) as a direct verification.
