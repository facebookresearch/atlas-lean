# Balls of the three-dimensional chaos game representation of proteins

Let amino acids
stand for their vertices (`vertex`), let $X_0 = (1, 1, 1)$, let $B$ be the closed ball of radius
$1$ centred at $X_0$, let $a = 4/(\sqrt3(1 + \sqrt5))$ and
$u = (\sqrt5 - 1)/(\sqrt5 + 2\sqrt3 - 1)$, and let $B_\omega$ and $B_{\omega\omega'}$ be the
closed balls controlled by an amino acid $\omega$ and by a dipeptide $\omega\omega'$ (`aminoBall`,
`dipeptideBall`). A protein
$\omega_1 \cdots \omega_N$ is a map `p : Fin N → AminoAcid` with $\omega_{i+1}$ equal to `p i`, and
$X_0, \dots, X_N$ are its chaos game points (`cgrPoint`).

Every vertex is at distance $1$ from $X_0$, distinct vertices are at distance at least $a$, each
vertex is at distance exactly $a$ from exactly three vertices, and $u = a/(2 + a)$. Moreover:

1. For every amino acid $\omega$, $B_\omega \subseteq B$ and the only point of $B_\omega$ on the
   boundary of $B$ is $\omega$. For all amino acids $\omega$ and $\omega'$,
   $B_{\omega\omega'} \subseteq B_{\omega'}$ and the only point of $B_{\omega\omega'}$ on the
   boundary of $B_{\omega'}$ is $u\,\omega + (1 - u)\,\omega'$.
2. For every protein, $X_n \in B_{\omega_n}$ for $1 \le n \le N$, and
   $X_n \in B_{\omega_{n-1}\omega_n}$ for $2 \le n \le N$.
3. The balls of distinct amino acids have disjoint interiors, and the balls of two amino acids
   whose vertices are at distance $a$ meet in exactly one point.
4. For every protein and all amino acids $\omega$ and $\omega'$, the number of $n$ with
   $0 \le n \le N$ and $X_n \in B_\omega$ equals the number of $i$ with $1 \le i \le N$ and
   $\omega_i = \omega$, and the number of $n$ with $0 \le n \le N$ and $X_n \in B_{\omega\omega'}$
   equals the number of $i$ with $1 \le i < N$, $\omega_i = \omega$ and $\omega_{i+1} = \omega'$.
5. For proteins $\omega_1 \cdots \omega_N$ and $\omega'_1 \cdots \omega'_{N'}$ with chaos game
   points $X_n$ and $X'_m$, if $X_n = X'_m$ then $n = m$ and $\omega_i = \omega'_i$ for
   $1 \le i \le n$: the point $X_n$ determines $n$ and the prefix $\omega_1 \cdots \omega_n$.

Clauses 1, 2 and 4 are parts (1)–(4) and (6) of Theorem 1 of Sun, Pei, He and Yau (2020). Its
part (5) says that the balls of distinct amino acids do not meet and that the balls of adjacent
vertices are tangent; for closed balls, as here, tangent balls meet in one point, so clause 3
states disjoint interiors instead. Its part (7) says that, for one protein and one $n$, the point
$X_n$ determines $\omega_1 \cdots \omega_n$; clause 5 is stronger, as it compares two proteins of
any lengths and also recovers $n$.

## Sources

- Z. Sun, S. Pei, R. L. He and S. S.-T. Yau, *A novel numerical representation for proteins: three-dimensional chaos game representation and its extended natural vector*, Computational and Structural Biotechnology Journal 18 (2020), 1904–1913, Theorem 1, <https://doi.org/10.1016/j.csbj.2020.07.004>.
