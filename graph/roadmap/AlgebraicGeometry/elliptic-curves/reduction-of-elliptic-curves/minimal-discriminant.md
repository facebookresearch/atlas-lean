# Minimal discriminant of an elliptic curve over a number field

Let $L$ be a number field with ring of integers $\mathcal{O}_L$, and let $W$ be a Weierstrass equation
over $L$. For a maximal ideal $\mathfrak{p}$ of $\mathcal{O}_L$, let $\delta_\mathfrak{p}(W)$ be the
least order $\operatorname{ord}_\mathfrak{p}(\Delta_{C \cdot W})$ of the discriminant among the
Weierstrass equations $C \cdot W$ obtained from $W$ by the variable changes $C$
($x = u^2 x' + r$, $y = u^3 y' + u^2 s x' + t$, $u \in L^\times$, $r, s, t \in L$) that are integral
at $\mathfrak{p}$; for $\Delta_W \ne 0$ this set of orders is nonempty, and for $\Delta_W = 0$ it is
empty and $\delta_\mathfrak{p}(W) = 0$. The **minimal discriminant** of $W$ is the ideal

$$\Delta_{W/L} = \prod_{\mathfrak{p}} \mathfrak{p}^{\delta_\mathfrak{p}(W)}$$

of $\mathcal{O}_L$, the product running over the maximal ideals of $\mathcal{O}_L$. It is meant for
$\Delta_W \ne 0$; for $\Delta_W = 0$ every $\delta_\mathfrak{p}(W)$ is $0$ and the product is the unit
ideal.

## Sources

- J. H. Silverman, "Heights and elliptic curves", in G. Cornell and J. H. Silverman (eds.),
  *Arithmetic Geometry* (Storrs, 1984), Springer, New York, 1986, 253–265,
  <https://doi.org/10.1007/978-1-4613-8655-1_10>: p. 254, the minimal discriminant $\Delta_{E/K}$ in
  the list of notation ("this is an integral ideal of $K$"), and Remark 1.2 (3), its computation by
  Tate's algorithm or Laska's algorithm; p. 255, the minimal Weierstrass equation (2) at a finite
  place $v$, with discriminant $\Delta_v$ and $v(\Delta_v) = v(\Delta_{E/K})$; for standard facts on
  elliptic curves Silverman refers (p. 253) to S. Lang, *Elliptic Functions* (1973), S. Lang,
  *Elliptic Curves: Diophantine Analysis* (1978), J. H. Silverman, *The Arithmetic of Elliptic
  Curves* (1986), and J. Tate, "The arithmetic of elliptic curves", Invent. Math. 23 (1974), 179–206,
  as cited by Silverman.
- B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
  <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>: §1, p. 1, the minimal Weierstrass model
  of an elliptic curve over the fraction field of a discrete valuation ring.
