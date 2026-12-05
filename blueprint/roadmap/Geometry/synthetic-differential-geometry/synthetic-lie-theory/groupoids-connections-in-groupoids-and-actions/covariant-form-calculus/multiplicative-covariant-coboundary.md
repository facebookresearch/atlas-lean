# Multiplicative covariant coboundary in a KL envelope bundle

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$, and the openness
notion with formally étale open inclusions used for Kock manifolds. Identities
are uniform in generalized elements and parameters.

For a coherent KL envelope bundle with algebra-preserving transport
$Q_{xy}:A_y\to A_x$ preserving $G$, define for $k\ge2$

$$
d_\cdot^Q\omega=Q_{x_0x_1}\omega(x_1,\ldots,x_{k+1})
\prod_{i=1}^{k+1}\omega(x_0,\ldots,\widehat x_i,\ldots,x_{k+1})^{(-1)^i}.
$$

Use increasing index order. In degree one the ordered expression is
$\omega(x,y)Q_{xy}(\omega(y,z))\omega(x,z)^{-1}$; in degree zero it is
$g(x)^{-1}Q_{xy}(g(y))$. These produce group-bundle-valued forms with the
first-vertex normalization. Algebra trivializations and the higher face-factor
result justify order independence for $k\ge2$.

## Depends on

- [Simplicial forms with values in a group bundle](group-bundle-forms.md)
- [Locally trivial KL algebra bundles](kl-algebra-bundle.md)

## Proof depends on

- [Face factors of higher group-valued forms commute](../../group-valued-forms/commuting-face-factors.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §6.3 (‘Differential forms with values in a group bundle’);
  the treatment of multiplicative covariant coboundary in a kl envelope bundle.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  (6.3.1)–(6.3.3). These are locators in that beta, not in the printed edition.
