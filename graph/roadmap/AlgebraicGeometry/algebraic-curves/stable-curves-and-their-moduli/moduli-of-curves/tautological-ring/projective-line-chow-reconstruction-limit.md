# The Chow reconstruction limit of equivariant projective-line theory

Work over $\mathbb C$ with rational Chow groups. Let $\mathbb C^*$ act on $\mathbb P^1$ with weights $(0,1)$, by $t\cdot[x:y]=[x:ty]$. Let $\lambda$ be the equivariant first Chern class of the dual of the weight-one representation, $H=c_1^{\mathbb C^*}(\mathcal O(1))$ for the induced linearization, and $q$ the Novikov variable for the degree of a map to $\mathbb P^1$. Put $h=H-\lambda/2$ and $\phi=\lambda^2/4+q$. The quantum product in the basis $(1,h)$ satisfies $h^2=\phi$. The pairing $\eta$ has matrix $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ in this basis, so its inverse bivector is $\eta^{-1}=1\otimes h+h\otimes 1$.

Let $\Omega^{\mathbb P^1}$ be the small equivariant Gromov–Witten cohomological field theory: for $g,n\ge0$ with $2g-2+n>0$, the coefficient of $q^\delta$ on inputs $v_1,\ldots,v_n$ is the stabilization pushforward of the degree-$\delta$ virtual class of stable maps intersected with $\prod_i\operatorname{ev}_i^*v_i$, where $\operatorname{ev}_i$ evaluates the map at marking $i$. Rewrite the coefficients in $\lambda,\phi$. For each $d\ge0$, multiply the component of ordinary Chow codimension $d$ by $(-4/(3\lambda^2))^d$, leaving the coefficient parameters unchanged. The rescaled theory is defined over $\mathbb Q[\lambda^{-1},\phi]$. Specializing $\lambda^{-1}=0$ gives a theory $\Omega$ over $\mathbb Q[\phi]$ with state module $V=\mathbb Q[\phi]\{1,h\}$.

For any stable $(g,n)$ and $b\in\{0,\ldots,n\}$, its degree-zero theory $\omega$ has value on $b$ inputs $h$ and $n-b$ inputs $1$ given by

$$
\omega_{g,n}(1^{\otimes(n-b)},h^{\otimes b})=
\begin{cases}
2^g\phi^{(g-1+b)/2},&g-1+b\text{ even},\\
0,&g-1+b\text{ odd}.
\end{cases}
$$

Define the formal series

$$
A(u)=\sum_{m\ge0}\frac{(6m)!}{(3m)!(2m)!}\left(\frac{-u}{1728}\right)^m,
\qquad
B(u)=\sum_{m\ge0}\frac{(6m)!}{(3m)!(2m)!}\frac{1+6m}{1-6m}\left(\frac{-u}{1728}\right)^m.
$$

For a series $F$, let $F^{\mathrm{ev}}(u)=(F(u)+F(-u))/2$ and $F^{\mathrm{odd}}(u)=(F(u)-F(-u))/2$. The inverse reconstruction matrix $K(z)$, with columns giving the images of $1,h$ in that order, is

$$
K(z)=\left.
\begin{pmatrix}
 A^{\mathrm{ev}}(u)&\phi^{1/2}B^{\mathrm{odd}}(u)\\
 \phi^{-1/2}A^{\mathrm{odd}}(u)&B^{\mathrm{ev}}(u)
\end{pmatrix}\right|_{u=z/\phi^{3/2}}.
$$

Here a formal square root of $\phi$ can be used to write the substitution; the even and odd exponents ensure that the entries have coefficients in $\mathbb Q[\phi,\phi^{-1}]$. The matrix has $K(0)=\mathrm{Id}$ and satisfies $(K(z)\otimes K(-z))\eta^{-1}=\eta^{-1}$.

The following reconstruction gives $\Omega_{g,n}(v_1,\ldots,v_n)$ in rational Chow after inverting $\phi$. Sum over isomorphism classes of stable graphs of type $(g,n)$ and weight each gluing pushforward by $1/|\operatorname{Aut}\Gamma|$, with automorphisms fixing the numbered legs. At a vertex $v$ of genus $g(v)$ and valence $n(v)$, use $\omega_{g(v),n(v)+k}$ and sum over $k\ge0$ extra markings with weight $1/k!$, pushing forward along the map that forgets those markings. The insertions are:

- At leg $i$, use $K(\psi_i)v_i$.
- At an edge, use the two tensor slots of $E(x,y)=(\eta^{-1}-(K(x)\otimes K(y))\eta^{-1})/(x+y)$, with $x,y$ the cotangent classes of the two half-edges. This is a formal power series because the numerator vanishes at $y=-x$ by the symplectic identity.
- At each extra marking, use $T(\psi)=\psi(1-K(\psi)1)$, with $1$ the unit vector. The variable $\psi$ is the cotangent class at that extra marking, and $T(z)$ starts in degree two.

Expand the edge bivectors in basis tensors before evaluating the vertex forms and sum over the resulting assignments to half-edges. Leg and edge cotangent classes are on the vertex factors before adding the extra markings; their factors multiply the forgetful pushforwards. This sum is finite in each codimension: forgetting $k$ points lowers codimension by $k$, whereas their insertions have codimension at least $2k$. In particular, despite the Laurent coefficients in $K$, the Chow class reconstructed by this sum has no negative powers of $\phi$.

## Depends on

- [Frobenius algebras and WDVV associativity equations from cohomological field theories](../cohfts-and-frobenius-manifolds/wdvv-associativity-equations-from-cohfts.md)
- [Cotangent line classes](psi-classes-on-mbar-gn.md)
- [Additive generation by decorated boundary strata](decorated-strata-additive-generators.md)

## Proof depends on

- [The string equation](string-equation-for-psi-classes.md)
- [The dilaton equation](dilaton-equation-for-psi-classes.md)
- [Mumford's Grothendieck–Riemann–Roch formula for the Hodge bundle](mumford-grr-formula-for-hodge-bundle.md)
- [Frobenius algebras and WDVV associativity equations from cohomological field theories](../cohfts-and-frobenius-manifolds/wdvv-associativity-equations-from-cohfts.md)

## Proof

In map degree $\delta$, the virtual dimension is $2g-2+n+2\delta$, so on inputs $H^{a_i}$ with $a_i\in\{0,1\}$ the coefficient of $q^\delta$ has equivariant codimension $g-1-2\delta+\sum_i a_i$. This makes the unrescaled theory polynomial in $q$ and $\lambda$ and hence in $\phi$ and $\lambda$. The quantum product and pairing give the stated degree-zero theory by gluing.

Janda's localization argument groups fixed loci by the stabilized source graph. The trees that contract to a marking, to a node, or to an unmarked point produce the leg, edge, and extra-marking insertions, respectively. The string and dilaton equations normalize the contributions from extra markings, and the Hodge contribution is incorporated in the reconstruction matrix by Mumford's formula. This proves reconstruction in Chow for this equivariant Gromov–Witten theory; no general classification theorem in Chow is required.

Rescaling ordinary codimension replaces the matrix variable $z$ by $-4z/(3\lambda^2)$. In the stationary-phase expression for the inverse matrix, the two series $F_0(x,y),F_1(x,y)$ lie in $\mathbb Q[y][[x]]$; after rescaling, their arguments are $x=z/(6\phi^{3/2})$ and $y=4\phi/\lambda^2$. Thus the rescaled reconstruction is defined with coefficients in $\mathbb Q[\lambda^{-1},\phi,\phi^{-1}]$. The rescaled geometric theory is defined over $\mathbb Q[\lambda,\lambda^{-1},\phi]$. Equality in Chow puts its coefficients in the intersection $\mathbb Q[\lambda^{-1},\phi]$. At $\lambda^{-1}=0$, the series satisfy $F_0(x,0)=A(6x)$ and $F_1(x,0)=B(6x)$, giving $K$ above. Specialization preserves the symplectic identity and the equality with the reconstructed class.

## Sources

- F. Janda, *Relations on $\overline{\mathcal M}_{g,n}$ via equivariant Gromov–Witten theory of $\mathbb P^1$*, Algebr. Geom. 4 (2017), [published article](https://content.algebraicgeometry.nl/2017-3/2017-3-018.pdf), (1.2), p. 312; (2.2)–(2.3), p. 316; §§3.1–3.4, (3.1)–(3.5), pp. 317–322; and Appendix §§A.1–A.5, pp. 324–332, for localization and reconstruction.
