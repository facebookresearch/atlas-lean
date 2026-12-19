# Degree bounds for automorphisms of natural completions

**Lemma (Blanc–Stampfli, Lemma 2.6, §2.1, p. 4).** Let $(X,B)$ be a natural completion of $\mathbb A^2_k$ over a field $k$. Identify $X\setminus B$ with $\mathbb A^2_k$ using the canonical embedding. Every $k$-automorphism of $X$ that preserves $B$ restricts to a polynomial automorphism of degree at most $1$ if $X=\mathbb P^2_k$, and at most $n$ if $X=\mathbb F_n$ with $n\ge 1$. The bounds refer to the maximum of the total degrees of the two coordinate polynomials.

**Proof.** For $X=\mathbb P^2_k$, every $k$-automorphism comes from an invertible $3\times 3$ matrix over $k$, up to scalar. In homogeneous coordinates $[a:b:c]$, preservation of the line $c=0$ forces the last row to be $(0,0,\lambda)$ with $\lambda\in k^\times$. On $[x:y:1]$ the last coordinate after applying the matrix is therefore $\lambda$. Dividing the first two coordinates by $\lambda$ gives affine-linear polynomials with invertible linear part, so the restriction has degree at most $1$.

For $X=\mathbb F_n$, the projection onto the second factor $\mathbb P^1_k$ gives the unique $\mathbb P^1$-bundle structure, so an automorphism of $X$ sends fibers to fibers and induces an automorphism of the base. It preserves $E_n$, the unique section of self-intersection $-n$. Since it preserves the boundary $E_n\cup L_n$, it also preserves the fiber $L_n$ over $[1:0]$. The base automorphism thus fixes $[1:0]$ and acts on $y=u/v$ as $y\mapsto b_0y+c_0$, where $b_0\in k^\times$ and $c_0\in k$.

Write the restriction as $(x,y)\mapsto(Q(x,y),b_0y+c_0)$ with $Q\in k[x,y]$. Composing with the inverse affine change in the second coordinate gives an automorphism that fixes $y$. Its first coordinate and that of its inverse are polynomials in $x$ over $k[y]$. Their degrees in $x$ multiply under composition, since $k[y]$ is a domain, and the composition is $x$. Thus both degrees are $1$, and the two coefficients of $x$ multiply to $1$ in $k[y]$. In particular $Q(x,y)=a_0x+P(y)$ with $a_0\in k^\times$ and $P\in k[y]$.

In the chart $b\ne 0$, $u\ne 0$ of $\mathbb F_n$, use coordinates $w=a/b$ and $z=v/u$: the defining equation gives $c/b=z^n$. This chart contains $L_n\setminus E_n$, where $z=0$. On its overlap with the affine plane, $w=xy^{-n}$ and $z=y^{-1}$. The image coordinate $w'$ is therefore

$$
w'=\frac{a_0w+z^nP(z^{-1})}{(b_0+c_0z)^n}.
$$

The automorphism maps $L_n\setminus E_n$ to itself, so $w'$ is regular along $z=0$ in this chart. The denominator is nonzero there because $b_0\ne 0$. Hence the numerator cannot have negative powers of $z$. The term $a_0w$ has no such powers, so $z^nP(z^{-1})\in k[z]$. This means $P$ has no term of degree greater than $n$. Both affine coordinate polynomials consequently have total degree at most $n$, since $n\ge 1$.

## Depends on

- [Natural completion of the affine plane](natural-completion-of-the-affine-plane.md), for the two boundary pairs and their affine coordinates.

## Sources

- Jérémy Blanc and Immanuel Stampfli, [*Automorphisms of the plane preserving a curve*](https://doi.org/10.14231/AG-2015-009), *Algebraic Geometry* **2** (2015), no. 2, 193–213. [Author version](https://arxiv.org/pdf/1304.2549v2), §2.1, Example 2.2, pp. 3–4, for the Hirzebruch surface coordinates, section, and fiber; Lemma 2.6, p. 4, for the restrictions of boundary-preserving automorphisms; and §1, p. 1, for the coordinate description of $J_n$.
