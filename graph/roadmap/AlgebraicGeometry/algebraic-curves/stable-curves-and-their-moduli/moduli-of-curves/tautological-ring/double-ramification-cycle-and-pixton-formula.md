# Double ramification cycles and the Janda–Pandharipande–Pixton–Zvonkine formula

Let $g,n\geq 0$ be integers with $2g-2+n>0$, and let $A=(a_1,\ldots,a_n)\in\mathbb Z^n$ satisfy $\sum_i a_i=0$. Work in the rational Chow ring of $\overline{\mathcal M}_{g,n}$. Let $\mathrm{DR}_g(A)$ be the pushforward of the virtual fundamental class of connected stable maps to rubber with the profiles specified by $A$.

For each positive integer $r$, let $G_{g,n}$ be the set of isomorphism classes of connected stable graphs of genus $g$ with $n$ labeled legs. For $\Gamma\in G_{g,n}$, write $V(\Gamma)$ and $E(\Gamma)$ for its vertices and edges, $g(v)$ for the genus of a vertex, and $n(v)$ for its valence including legs. Thus $2g(v)-2+n(v)>0$ and $\sum_v g(v)+h^1(\Gamma)=g$, where $h^1(\Gamma)=|E(\Gamma)|-|V(\Gamma)|+1$. Write $\xi_\Gamma$ for the map from $\prod_v\overline{\mathcal M}_{g(v),n(v)}$ that glues each pair of branches belonging to an edge, and $\psi_h$ for the cotangent line class at the marking given by a leg or edge half-edge $h$ on its vertex factor.

Let $W_{\Gamma,r}(A)$ consist of assignments $w$ of integers in $\{0,\ldots,r-1\}$ to the legs and edge half-edges such that $w(h_i)\equiv a_i\pmod r$ at leg $i$, $w(h)+w(h')\equiv0\pmod r$ at every edge $\{h,h'\}$, and the sum of all weights incident at each vertex is $0\pmod r$. Pixton's class $P_g^{d,r}(A)$ is the codimension-$d$ part, taken after gluing pushforward, of

$$
\sum_{\Gamma\in G_{g,n}}\frac{1}{|\operatorname{Aut}(\Gamma)|\,r^{h^1(\Gamma)}}\sum_{w\in W_{\Gamma,r}(A)}\xi_{\Gamma*}\left(\prod_{i=1}^{n}\exp(a_i^2\psi_{h_i})\prod_{\{h,h'\}\in E(\Gamma)}\frac{1-\exp(-w(h)w(h')(\psi_h+\psi_{h'}))}{\psi_h+\psi_{h'}}\right).
$$

Here graph automorphisms preserve the vertex genera, incidence, edge pairings, and leg labels. Each edge quotient is a formal series, with the denominator canceled in every term of the numerator before evaluation in the Chow ring. An empty product is $1$.

For each fixed $g,n,A,d$ with $d\geq0$, the classes $P_g^{d,r}(A)$ agree for all sufficiently large integers $r$ with a polynomial in $r$ whose coefficients lie in $R^d(\overline{\mathcal M}_{g,n})$. If $P_g^{d,0}(A)$ denotes the value of that polynomial at $0$, then

$$
\mathrm{DR}_g(A)=2^{-g}P_g^{g,0}(A)\quad\text{in }A^g(\overline{\mathcal M}_{g,n})_{\mathbb Q}.
$$

In particular the double ramification class is tautological. Evaluation at $0$ is a polynomial constant term, not a sum over weightings modulo $0$.

## Depends on

- [The tautological ring $R^*(\overline{\mathcal M}_{g,n})$](tautological-ring-of-mbar-gn.md)
- [Double ramification cycle from rubber stable maps](double-ramification-cycle-from-rubber.md)
- [Weighted Graph Class](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal M}_{g,n}$](psi-classes-on-mbar-gn.md)

## Proof depends on

- [Polynomiality of Pixton's weighting sums](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-polynomiality.md)
- [Pixton's class as a constant term of scaled root Chern classes](pixton-class-from-scaled-root-chern-classes.md)
- [Rubber cycle from the constant term of root localization](rubber-cycle-from-root-localization.md)

## Proof

Polynomiality of the normalized weighting sums gives the polynomial assertion. In codimension $g$, relative virtual localization identifies the rubber cycle with the constant term of the root Chern pushforward scaled by $r$. The scaled Chern class comparison identifies the same constant term with $2^{-g}P_g^{g,0}(A)$.

## Remarks

- For $g=0$, the only codimension-zero contribution is the graph with one vertex and no edges, giving $\mathrm{DR}_0(A)=1$.
- For $A=0$, the rubber moduli space is identified with $\overline{\mathcal M}_{g,n}$. Its obstruction bundle is the dual of the Hodge bundle, so $\mathrm{DR}_g(0,\ldots,0)=(-1)^g\lambda_g$, where $\lambda_g$ is the top Chern class of the Hodge bundle.

## Sources

- F. Janda, R. Pandharipande, A. Pixton, and D. Zvonkine, [*Double ramification cycles on the moduli spaces of curves*](https://pmihes.centre-mersenne.org/articles/10.1007/s10240-017-0088-x/), Publ. Math. IHÉS 125 (2017), 221–266, §0.4.2, Proposition 3 and Theorem 1; §0.5.1 and §0.5.3 for the two specializations; §2.5.4, equation (29), for the final comparison ([open PDF](https://arxiv.org/pdf/1602.04705), pp. 10–14 and 40).
