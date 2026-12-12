# The Weierstrass parametrization is a bijection

Let $L$ be a period pair with lattice
$\Lambda$, invariants $g_2, g_3$, Weierstrass function $\wp$ and derivative $\wp'$. The map
$\mathbb{C}/\Lambda \to E_L(\mathbb{C})$, $z \mapsto (\wp(z), \wp'(z))$ for $z \notin \Lambda$ and
$z \mapsto \infty$ for $z \in \Lambda$, onto the complex points of $Y^2 = 4X^3 - g_2X - g_3$
together with the point at infinity, is a bijection.

## Sources

- Milne, *Elliptic Curves*, 2nd ed., Chapter III, §3, Proposition 3.7, p. 95, which states that this map is an isomorphism of Riemann surfaces; the Lean statement is only its bijectivity.
