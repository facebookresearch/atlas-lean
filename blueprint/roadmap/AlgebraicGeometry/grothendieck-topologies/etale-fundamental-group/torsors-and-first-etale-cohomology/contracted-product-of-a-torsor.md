# The contracted product of a torsor along a homomorphism

Let $(\mathcal{C}, J)$ be a site, $R$ a ring, $f \colon M \to M'$ a morphism of sheaves of
$R$-modules and $P$ an $M$-torsor. The *contracted product* $P \times^M M'$ is the sheafification
of the presheaf

$$U \longmapsto \bigl(P(U) \times M'(U)\bigr) / \sim, \qquad (p \cdot m, m') \sim (p, f(m) + m'),$$

with $M'$ acting by $[p, m'] \cdot n = [p, m' + n]$. It is an $M'$-torsor, and the map
$P \to P \times^M M'$, $p \mapsto [p, 0]$, satisfies $[p \cdot m, 0] = [p, 0] \cdot f(m)$.

For $M$ and $M'$ constant sheaves of finite abelian groups on the small étale site of a scheme $X$,
and $P$ the torsor of a Galois covering $V \to X$ with group $M$, the contracted product is the
torsor of the Galois covering $(V \times M')/M \to X$, the quotient of $V \times M'$ by
$(v \cdot m, m') \sim (v, f(m) + m')$, on which $M'$ acts by translation.

## Depends on

- [Torsors under a sheaf of modules](torsors-under-a-sheaf-of-modules.md), for torsors
- [The torsor of a Galois covering](torsor-of-a-galois-covering.md), for the torsor of $V$

## Sources

- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé XI, §4, pp. 227–228 (the
  associated bundle $E^{(P)} = (P \times_S E)/G$ for $G$ acting on $P \times_S E$ by
  $(x, y) \mapsto (xg, g^{-1} y)$, and for a homomorphism of $S$-groups $G \to H$, with $E = H$, the
  principal bundle $P^{(H)}$ under $H$, functorial in $G \to H$ and compatible with base change).
