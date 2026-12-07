# The Freudenthal suspension theorem

Let $(X,x_0)$ be a CW complex based at a vertex. Suppose $n\geq 1$,
$X$ is path-connected, and $\pi_i(X,x_0)=0$ for $1\leq i<n$.
Let $I=[0,1]$ and take the reduced suspension and its quotient basepoint
$*$ to be

$$
\Sigma X=(X\times I)/(X\times\partial I\cup\{x_0\}\times I).
$$

Give $\Omega\Sigma X$ the topology of the subspace of the compact-open
path space consisting of paths from $*$ to $*$, based at the constant
path $c_*$. The suspension unit is the based map

$$
\eta_X:X\longrightarrow\Omega\Sigma X,\qquad
\eta_X(x)(t)=[x,t].
$$

Write $\pi_i(Y,y)$ for homotopy classes of maps $I^i\to Y$ sending the
boundary to $y$, with homotopies fixing the boundary. For $i\geq 1$, the
induced map $\pi_i(X,x_0)\to\pi_i(\Omega\Sigma X,c_*)$ is an isomorphism when
$i<2n-1$ and a surjection when $i=2n-1$. Under the identification
$\pi_i(\Omega\Sigma X,c_*)\cong\pi_{i+1}(\Sigma X,*)$, it sends a based
sphere representative $a$ to its suspension $[u,t]\mapsto[a(u),t]$.

## Depends on

- [CW complexes](../cw-complex.md)
- [Pointed topological spaces](../../../not-yet-classified/pointed-top-cat/pointed-top-cat.md)
- [Smash product of based spaces](../../stable-homotopy-theory/smash-product-of-based-spaces.md)
- [Compact-open path object](../../../categorical-topology/compact-open-homotopy-pullbacks/path-object.md)

## Proof depends on

- [Long exact sequence of homotopy groups of a pair](homotopy-les-pair.md)
- [Homotopy groups of a connected CW pair and of its quotient](cw-pair-quotient-homotopy-isomorphism.md)
- [A quotient times the identity on a locally compact space](../../../not-yet-classified/quotient-product/prod-map-left.md)

## Expansion

Use the reduced cone $C'X=(X\times I)/(X\times\{0\}\cup\{x_0\}\times I)$,
with $X$ embedded at time $1$. Give $I$ its CW structure with two vertices
and one open edge. By the CW product theorem, its compactness makes the
product CW topology on
$X\times I$ the ordinary product topology. The union
$X\times\{0\}\cup\{x_0\}\times I$ is a subcomplex. Collapsing it gives
$C'X$ with its quotient CW structure, and the image of $X\times\{1\}$
is a subcomplex identified with $X$. Indeed, on the union of the two
closed subcomplexes, projection on $X\times\{1\}$ and the constant map
on the collapsed subcomplex agree at $(x_0,1)$ and descend to the
inverse. Collapsing the resulting copy of $X$ identifies $C'X/X$
with the displayed reduced suspension by the quotient universal property.
The map $(x,t,s)\mapsto[x,(1-s)t]$ is continuous and constant on the
collapsed subcomplex at each $s$. The defining quotient of $C'X$ times
the identity of the compact interval is again a quotient map, so this
map descends to the contraction of $C'X$.

The pair sequence shows $(C'X,X)$ is $n$-connected and identifies
$\pi_{i+1}(C'X,X,x_0)$ with $\pi_i(X,x_0)$ by restriction to the
time-$1$ face. The quotient comparison for this pair uses connectivities
$n$ and $n-1$. It gives the isomorphism in relative degree $i+1<2n$
and surjectivity at $i+1=2n$.

For the compact-open topology, evaluation of paths is continuous:
if $\gamma(t)\in U$ for $U$ open, choose a compact neighborhood $K$ of
$t$ in $I$ with $\gamma(K)\subseteq U$. The subbasic set of paths taking
$K$ into $U$, times the interior of $K$ in $I$, is sent into $U$.
Conversely, for a continuous family on $Z\times I$, the condition that
an entire compact $K\subseteq I$ maps into $U$ is open in $Z$, by the
tube lemma. Thus currying and evaluation identify continuous families
of paths in both directions. Applied to the quotient map, this gives
continuity of $\eta_X$ with the displayed endpoints and basepoint.

A based representative $a:I^i/\partial I^i\to X$ extends to the relative
cube by $(u,t)\mapsto[a(u),t]$ in $C'X$. Collapsing the time-$1$ face
as well gives the suspension of $a$ in $C'X/X$. For a loop-valued map
on $I^i$, evaluating gives a map on $I^i\times I$ constant on
$(\partial I^i\times I)\cup(I^i\times\partial I)$; currying gives the
inverse correspondence. The same argument with parameter space
$I^i\times I$ (the extra interval is homotopy time) preserves both loop
endpoints and the entire based boundary during a homotopy. These
correspondences preserve concatenation in the first cube coordinate.
In particular the adjoint of $\eta_X\circ a$ is the same suspension
representative, with the time-$1$ face convention fixed above.

## Sources

- J. Peter May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, Chapter 8, §§1–2 (pp. 57–58), and Chapter 11, §2 (p. 85), the Freudenthal theorem and its reduced-cone proof.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Example 0.10 (reduced suspension) and §4.2, Theorem 4.23 and Corollary 4.24 (pp. 360–361), and Proposition 4.28 (the connected pair and quotient comparison).
- Hatcher, *Algebraic Topology*, Chapter 0, “Operations on Spaces” (pp. 8–9), CW quotients; Appendix, Theorem A.6 (p. 524), the CW product with a compact factor; and Proposition A.14 (pp. 530–531), compact-open evaluation and currying.
