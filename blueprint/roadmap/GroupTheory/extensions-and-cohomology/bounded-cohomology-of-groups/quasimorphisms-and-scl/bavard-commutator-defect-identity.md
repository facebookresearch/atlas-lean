# Bavard's commutator identity for the defect of a homogeneous quasimorphism

For every homogeneous quasimorphism $\phi \in Q^h(G)$, the defect equals the supremum of $|\phi|$ over all single commutators: $D(\phi) = \sup_{g, h \in G} |\phi([g, h])|$.

**Lemma (Bavard, 1991).** For every group $G$ and every homogeneous quasimorphism $\phi \in Q^h(G)$,

$$
D(\phi) = \sup_{g, h \in G} \bigl|\phi([g, h])\bigr|,
$$

where $[g, h] = g h g^{-1} h^{-1}$.

**Proof outline.** Conjugacy invariance gives $\phi(g h g^{-1}) + \phi(h^{-1}) = 0$, hence

$$
|\phi([g, h])| = |\phi(g h g^{-1} \cdot h^{-1}) - \phi(g h g^{-1}) - \phi(h^{-1})| \le D(\phi)
$$

for all $g, h \in G$. Conversely, by induction on $n \ge 1$, the element $w_n = a^{2n} b^{2n} (ab)^{-2n}$ is a product of $n$ commutators in $G$: for $n = 1$, $a^2 b a^{-1} b^{-1} a^{-1} = [a, a b a^{-1}]$, and in general $w_n = a(a^{2n-1} b^{2n-1} (ba)^{-2n+1})a^{-1}$; the induction step uses

$$
\bigl[a^{-2m+1} b^{-2m} a^{-2},\; a b^{-1} a^{2m-1}\bigr] = a\bigl(a^{-2m} b^{-2m} a^{-1} b^{-1} a^{2m+1} b^{2m+1}\bigr)a^{-1}
$$

together with the induction hypothesis applied to $a^{-1}$ and $b^{-1}$ (Calegari Lemma 2.24). Writing $w_n = \prod_{i=1}^n [x_i, y_i]$ and grouping factors gives $|\phi(w_n)| \le n\,S + (n - 1)D(\phi)$ where $S = \sup_{g, h} |\phi([g, h])|$; on the other hand,

$$
|\phi(w_n) - 2n(\phi(a) + \phi(b) - \phi(ab))| \le 2 D(\phi).
$$

Dividing by $2n$, letting $n \to \infty$, and taking the supremum over $a, b \in G$ gives $D(\phi) \le \frac{1}{2}(S + D(\phi))$, hence $D(\phi) \le S$.

## Depends on

- [Homogeneous quasimorphism](homogeneous-quasimorphism.md)

## Proof depends on

- [Conjugacy invariance and abelian additivity of homogeneous quasimorphisms](conjugacy-invariance-and-commutator-bounds.md)

## Sources

- Christophe Bavard, *Longueur stable des commutateurs*, Enseign. Math. (2) 37 (1991), 109–150, [DOI 10.5169/seals-58734](https://doi.org/10.5169/seals-58734), Lemma 3.6.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Lemma 2.24.
