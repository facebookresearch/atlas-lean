# Pixton's parity-decorated strata sum

For nonnegative integers $g,n$ with $2g-2+n>0$, let $G_{g,n}$ be the set of isomorphism classes of connected stable graphs of genus $g$ with $n$ numbered legs. A vertex $v$ has genus $g(v)\ge0$ and valence $n(v)$ counting legs and edge half-edges, with $2g(v)-2+n(v)>0$. Loops and multiple edges are allowed. Write $h^1(\Gamma)=|E(\Gamma)|-|V(\Gamma)|+1$; then $g=\sum_v g(v)+h^1(\Gamma)$. Graph automorphisms preserve the vertex genera and fix every numbered leg.

Write $[\Gamma,m]$ for the formal strata-algebra class of a graph decorated by a monomial $m$ in cotangent classes $\psi$ at its flags and classes $\kappa_j=\pi_*(\psi_{n(v)+1}^{j+1})$ on its vertex factors, where $\pi$ forgets one marking. The rational strata algebra $\mathcal S_{g,n}$ has these decorated graphs as formal generators, with decorations taken up to graph isomorphism and truncated above the dimension of each vertex factor. Extend $[\Gamma,m]$ linearly in $m$. Codimension is the decoration degree plus $|E(\Gamma)|$, with $\deg\psi=1$ and $\deg\kappa_j=j$. The map $\rho$ sends $[\Gamma,m]$ to the gluing pushforward of $m$ from $\prod_v\overline{\mathcal M}_{g(v),n(v)}$ to $\overline{\mathcal M}_{g,n}$, without any automorphism factor in this map.

Fix $\mathbf a=(a_1,\ldots,a_n)\in\{0,1\}^n$ and use the series $A,B$ of the [Chow reconstruction limit](projective-line-chow-reconstruction-limit.md). For each graph, work with commuting parity variables $\zeta_v$ satisfying $\zeta_v^2=1$. Expand in the basis with each exponent zero or one; coefficient extraction with any integer exponent means extraction after reducing that exponent modulo two. At a leg $i$ incident to vertex $v(i)$, set

$$
L_i=\begin{cases}
A(\zeta_{v(i)}\psi_i),&a_i=0,\\
\zeta_{v(i)}B(\zeta_{v(i)}\psi_i),&a_i=1.
\end{cases}
$$

For an edge $e$ with cotangent variables $x,y$ at its two half-edges, first use two independent parity variables $s,r$ and form

$$
D(s,r;x,y)=\frac{s+r-A(sx)\,rB(ry)-sB(sx)\,A(ry)}{x+y}.
$$

This quotient is formed in the formal series ring over $\mathbb Q[s,r]/(s^2-1,r^2-1)$ before substituting the parity variables of the incident vertices, even for a loop. Indeed, at $\phi=1$, encoding the first and second tensor slots of the bivector $E(x,y)$ from the reconstruction by $1,h\mapsto1,s$ and $1,h\mapsto1,r$, respectively, gives this numerator and hence a well-defined quotient. Denote the substituted edge factor by $D_e$.

For $k\ge0$, let $\pi_{v,k}$ forget $k$ extra markings on the factor at vertex $v$, and let $\psi_{v,j}$ denote the cotangent class of the $j$-th extra marking on its source. Set

$$
C_v=\sum_{k\ge0}\frac{1}{k!}(\pi_{v,k})_*\prod_{j=1}^k\psi_{v,j}\bigl(1-A(\zeta_v\psi_{v,j})\bigr).
$$

Here $k=0$ contributes $1$. The pushforward in the decoration is formal: for $b_1,\ldots,b_k\ge1$, replace $\prod_{j=1}^k\psi_{v,j}^{b_j+1}$ by $\sum_{\sigma\in\mathfrak S_k}\prod_{c}\kappa_{\sum_{j\in c}b_j}$, where $c$ ranges over the cycles of the permutation $\sigma$. Each $k$-summand has codimension at least $k$ after pushforward.

Define $P_{g,n}^d(\mathbf a)$ to be the codimension-$d$ part, for $d\ge0$, of

$$
\sum_{\Gamma\in G_{g,n}}\frac{1}{|\operatorname{Aut}\Gamma|\,2^{h^1(\Gamma)}}
\left[\Gamma,\;\left[\prod_v\zeta_v^{g(v)-1}\right]\!\left(\prod_v C_v\prod_{i=1}^n L_i\prod_{e\in E(\Gamma)}D_e\right)\right],
$$

where the inner brackets extract the indicated parity coefficient. All products over empty sets are $1$.

## Depends on

- [Additive generation by decorated boundary strata](decorated-strata-additive-generators.md)
- [Cotangent line classes](psi-classes-on-mbar-gn.md)
- [Arbarello–Cornalba and Mumford classes](kappa-classes-on-mbar-gn.md)
- [The Chow reconstruction limit of equivariant projective-line theory](projective-line-chow-reconstruction-limit.md)

## Remarks

The edge convention encodes $h$ by $\zeta_v$. With that convention and the vertex coefficient $\zeta_v^{g(v)-1}$, the printed $a_i=1$ leg factor accompanying (1.3) omits a factor of $\zeta_{v(i)}$: the second column of (3.5) at $\phi=1$ encodes $\zeta_{v(i)}B(\zeta_{v(i)}\psi_i)$. Equivalently, one can leave $B(\zeta_{v(i)}\psi_i)$ at that leg and increase the extracted parity exponent at $v(i)$ by one. The factor $1/k!$ in $C_v$ is the extra-marking weight of (2.3).

## Sources

- F. Janda, *Relations on $\overline{\mathcal M}_{g,n}$ via equivariant Gromov–Witten theory of $\mathbb P^1$*, Algebr. Geom. 4 (2017), [published article](https://content.algebraicgeometry.nl/2017-3/2017-3-018.pdf), §1, (1.1)–(1.3), pp. 311–313; (2.3), p. 316; (3.5), p. 322; and §3.6, pp. 323–324.
