# Bruhat–Tits tree quotient correspondence for supersingular isogeny graphs

For distinct primes $p$ and $\ell$, the supersingular $\ell$-isogeny graph $\mathcal{G}_\ell(p)$ is explicitly isomorphic to the finite quotient $\Gamma \backslash \mathcal{T}_\ell$ of the $(\ell + 1)$-regular Bruhat–Tits tree $\mathcal{T}_\ell$ of $\mathrm{PGL}_2(\mathbb{Q}_\ell)$ by the unit group $\Gamma = R[1/\ell]^\times / \mathbb{Z}[1/\ell]^\times$ of a maximal order $R \subset B_{p, \infty}$.

Let $p$ and $\ell$ be distinct primes, let $B_{p, \infty}$ be the definite quaternion algebra over $\mathbb{Q}$ ramified precisely at $p$ and $\infty$, and fix a maximal order $R \subset B_{p, \infty}$ corresponding under the Deuring correspondence to a base supersingular elliptic curve $E_0/\overline{\mathbb{F}}_p$.

Since $B_{p, \infty} \otimes_{\mathbb{Q}} \mathbb{Q}_\ell \cong M_2(\mathbb{Q}_\ell)$, the maximal $\mathbb{Z}_\ell$-orders in $M_2(\mathbb{Q}_\ell)$ (equivalently, homothety classes of $\mathbb{Z}_\ell$-lattices in $\mathbb{Q}_\ell^2$) form the vertices of the $(\ell + 1)$-regular **Bruhat–Tits tree** $\mathcal{T}_\ell$, with edges connecting pairs of maximal orders whose intersection is an Eichler order of level $\ell$.

Let $R[1/\ell]^\times = (R \otimes_{\mathbb{Z}} \mathbb{Z}[1/\ell])^\times$ act on $\mathcal{T}_\ell$ by conjugation via the local embedding $B_{p, \infty}^\times \hookrightarrow \mathrm{GL}_2(\mathbb{Q}_\ell)$, factoring through $\Gamma = R[1/\ell]^\times / \mathbb{Z}[1/\ell]^\times$. Then:

1. **Strong approximation and graph isomorphism:** The map sending a vertex $v \in \mathcal{T}_\ell$ (a local maximal order $O_v \subset M_2(\mathbb{Q}_\ell)$) to the global maximal order $R_v = R[1/\ell] \cap O_v \subset B_{p, \infty}$ induces an explicit isomorphism of $(\ell + 1)$-regular multigraphs

$$
\Gamma \backslash \mathcal{T}_\ell \;\xrightarrow{\;\sim\;}\; \mathcal{G}_\ell(p)
$$

(up to the Galois conjugation / dual-isogeny identification on curves not defined over $\mathbb{F}_p$).
2. **Cycles and endomorphisms:** Non-backtracking closed walks based at $E_0$ in $\mathcal{G}_\ell(p)$ lift bijectively to elements $\gamma \in \Gamma \setminus \{1\}$ (representing endomorphisms of $E_0$ of degree $\ell^k$), and oriented cycles correspond to hyperbolic axes in $\mathcal{T}_\ell$ fixed by elements of $\Gamma$.

## Depends on

- [The Deuring correspondence between supersingular curves and maximal orders](../supersingular-isogenies-and-quaternion-orders/deuring-correspondence.md)
- [Supersingular l-isogeny graphs](../supersingular-isogenies-and-quaternion-orders/supersingular-isogeny-graph.md)
- [The quaternion algebra ramified at p and infinity and its maximal orders](../supersingular-isogenies-and-quaternion-orders/quaternion-algebra-bp.md)

## Proof depends on

- [The Deuring correspondence between supersingular curves and maximal orders](../supersingular-isogenies-and-quaternion-orders/deuring-correspondence.md)
- [The quaternion algebra ramified at p and infinity and its maximal orders](../supersingular-isogenies-and-quaternion-orders/quaternion-algebra-bp.md)

## Expansion

Break down into: (1) construction of the Bruhat–Tits tree $\mathcal{T}_\ell$ of $\mathrm{PGL}_2(\mathbb{Q}_\ell)$ and its edge interpretation via Eichler orders of level $\ell$; (2) Eichler's strong approximation theorem showing every left $R$-ideal class has a representative of $\ell$-power norm; (3) bijection between $\Gamma$-orbits on vertices/edges of $\mathcal{T}_\ell$ and vertices/edges of the Pizer/supersingular $\ell$-isogeny graph.

## Sources

- A. K. Pizer, "Ramanujan graphs and Hecke operators", *Bulletin of the American Mathematical Society* **23** (1990), 127–137, [doi:10.1090/S0273-0979-1990-15918-X](https://doi.org/10.1090/S0273-0979-1990-15918-X).
- L. Goren and J. Love, "Supersingular curves with small non-integer endomorphisms", *Journal of Number Theory* **224** (2021), 241–273, [doi:10.1016/j.jnt.2020.12.011](https://doi.org/10.1016/j.jnt.2020.12.011).
- S. Arpin, C. Camacho-Navarro, K. Lauter, J. Lim, K. Nelson, T. Scholl, and J. Sotáková, "Adventures in supersingularland", *Experimental Mathematics* **32** (2023), 241–268, [doi:10.1080/10586458.2021.1926009](https://doi.org/10.1080/10586458.2021.1926009).
