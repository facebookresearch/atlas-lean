# Representability of the integral PEL moduli problem

The moduli problem $\mathcal M_H$ classifies abelian schemes with a polarization, endomorphisms
and a level structure (PEL), up to **isomorphism**. In the unitary case of interest the
endomorphism algebra in the datum is a CM field $E$, the order is $\mathcal O_E$ and the
involution is complex conjugation. Lan's representability theorem uses the following more general
data.

Let $B$ be a finite-dimensional semisimple $\mathbb Q$-algebra with involution $\ast$ such that
$\operatorname{Tr}_{B/\mathbb Q}(bb^\ast)>0$ for $b\ne 0$ (reduced trace). Let $O$ be a
$\ast$-stable $\mathbb Z$-order in $B$. For a commutative ring $R$ write
$R(1)=R\otimes_{\mathbb Z}\ker(\exp\colon\mathbb C\to\mathbb C^\times)$ and
$L_R=L\otimes_{\mathbb Z}R$. Fix a PEL lattice:

- A finite free $\mathbb Z$-module $L$ with left $O$-action and alternating bilinear form
  $\psi\colon L\times L\to\mathbb Z(1)$ satisfying $\psi(bx,y)=\psi(x,b^\ast y)$ for $b\in O$.
- A real algebra action $h$ of $\mathbb C$ on $L_{\mathbb R}$
  commuting with $O$, with $\psi(h(z)x,y)=\psi(x,h(\bar z)y)$. For either choice of $i=\sqrt{-1}$,
  the form $\psi(x,h(i)y)/(2\pi i)$ is symmetric positive definite on $L_{\mathbb R}$.

In $L_{\mathbb C}=V_0\oplus V_0^c$, the action of $h(z)$ is by $z$ on $V_0$ and by $\bar z$ on
$V_0^c$. In the CM field case the signature at $\tau\colon E\hookrightarrow\mathbb C$ is the pair
of multiplicities of $\tau$ in $V_0$ and $V_0^c$, respectively. Put
$F_0=\mathbb Q(\operatorname{Tr}_{\mathbb C}(b\mid V_0):b\in O)$, the reflex field.

Let $T$ be any set of rational primes coprime to the reduced-trace discriminant of $O$ and
to $[L^\sharp:L]$, where $L^\sharp=\{x\in L_{\mathbb Q}:\psi(x,L)\subseteq\mathbb Z(1)\}$.
Also exclude $2$ from $T$ if $B$ has a type D factor (a matrix algebra over the Hamilton
quaternions at a real place of its centre). Let $\mathbb Z_{(T)}$ invert all primes outside $T$.
Put $S_0=\operatorname{Spec}(\mathcal O_{F_0}\otimes_{\mathbb Z}\mathbb Z_{(T)})$; for
$T=\varnothing$ this is $\operatorname{Spec} F_0$.

Let $G_L(R)$ consist of pairs $(g,r)$ with $g$ an
$O\otimes_{\mathbb Z}R$-linear automorphism of $L_R$, $r\in R^\times$ and
$\psi(gx,gy)=r\psi(x,y)$. Take a compact open subgroup $H\subseteq G_L(\widehat{\mathbb Z}^{T})$,
where $\widehat{\mathbb Z}^{T}=\prod_{\ell\notin T}\mathbb Z_\ell$ over primes $\ell$.

Over a locally noetherian $S_0$-scheme $S$, the objects of $\mathcal M_H(S)$ are tuples
$(A,\lambda,\iota,\alpha_H)$ with the following data and conditions:

1. $A/S$ is an abelian scheme. The polarization $\lambda\colon A\to A^\vee$ has kernel of rank
   prime to every member of $T$ on each fibre.
2. The ring map $\iota\colon O\to\operatorname{End}_S(A)$ satisfies
   $\iota(b)^\vee\lambda=\lambda\iota(b^\ast)$ for all $b\in O$. For a $\mathbb Z$-basis $(b_j)$ of
   $O$ and indeterminates $X_j$, impose the polynomial identity

    $$
    \det\left(\sum_j X_j b_j\mid\operatorname{Lie}(A/S)\right)
    =\det\left(\sum_j X_j b_j\mid V_0\right),
    $$

   using the action induced by $\iota$ on the left and mapping the coefficients on the right
   into $\mathcal O_S$ by the structure map.
3. For each $n\ge 1$ prime to $T$, let $U(n)$ be the kernel of reduction modulo $n$ on
   $G_L(\widehat{\mathbb Z}^{T})$. At every such $n$ with $U(n)\subseteq H$, the level
   $\alpha_H$ specifies an $H/U(n)$-orbit of principal level-$n$ structures. These orbits
   must agree under reduction whenever $n\mid m$. A principal structure is a pair of
   isomorphisms of group schemes

    $$
    a\colon (L/nL)_S\xrightarrow{\sim} A[n],\qquad
    v\colon ((\mathbb Z/n\mathbb Z)(1))_S\xrightarrow{\sim}\mu_{n,S}.
    $$

   Here $a$ is $O$-linear and $e_\lambda(ax,ay)=v(\psi(x,y)\bmod n)$, where $e_\lambda$ is the
   Weil pairing with $\lambda$ applied to the second argument. At **every** geometric point
   $\bar s$ the pair must lift to isomorphisms from $L_{\widehat{\mathbb Z}^{T}}$ and
   $\widehat{\mathbb Z}^{T}(1)$ to the Tate modules away from $T$ of $A_{\bar s}$ and
   $\mathbb G_{m,\bar s}$, respectively, with the same equivariance and pairing conditions.
   These modules are the inverse limits of the groups of geometric $m$-torsion points for $m$
   prime to $T$, with transition maps given by multiplication by $m/n$ for $n\mid m$.

   The orbit is a subscheme of the product of the two isomorphism schemes that becomes, after
   a finite étale surjective base change, the disjoint union of the translates of one such pair.
   The action of $(g,r)\in H$ is by precomposition with $g$ and $r$ modulo $n$, respectively.

Arrows are $O$-linear isomorphisms of abelian schemes $f\colon A\to A'$ over $S$ satisfying
$f^\vee\lambda' f=\lambda$ and carrying each level orbit to the corresponding one by
$(a,v)\mapsto(f|_{A[n]}\circ a,v)$.

**Theorem (Lan).** This category fibred in groupoids is a smooth separated Deligne–Mumford stack
of finite type over $S_0$. If all objects have trivial automorphism groups, it is represented by
an algebraic space. This holds in particular for **neat** $H$: for each element of $H$, the only
root of unity belonging, for every $\ell\notin T$, to the group generated by the eigenvalues of
its $\ell$-component is $1$. Here one uses the representation on the lattice together with the
similitude character and compares roots of unity via embeddings
$\overline{\mathbb Q}\hookrightarrow\overline{\mathbb Q}_\ell$.

## Remarks

The source's claims beyond the statement above.

With the additional hypothesis that the action on $L$ extends to some maximal order in $B$
containing $O$, Lan gives a quasi-projective scheme over $S_0$ for the coarse moduli space, and
for $\mathcal M_H$ itself when $H$ is neat (revised thesis, Condition 1.4.3.10, opening of §6.4
and Chapter 7, Corollary 7.2.3.10).

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Dual abelian scheme](../abelian-schemes/dual-abelian-scheme.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [Isogenies of abelian schemes](../isogenies-of-abelian-schemes.md), for the torsion group schemes
- [Tate modules of abelian groups](../../../NumberTheory/algebraic-number-theory/galois-representations/tate-modules/tate-module.md),
  for the individual prime components on geometric fibres
- [Categories fibred in groupoids](../../algebraic-stacks/fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Algebraic spaces](../../algebraic-stacks/algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Deligne–Mumford stacks](../../algebraic-stacks/artin-and-deligne-mumford-stacks/deligne-mumford-characterization-by-unramified-diagonal.md),
  for the étale atlas condition

## Proof depends on

- [Grothendieck's existence theorem](../deformations-and-p-divisible-groups/grothendieck-existence-theorem.md),
  items 2 and 3 for effectivity of polarized formal deformations
- [Representability of the Hilbert functor](../../algebraic-stacks/moduli-and-stack-cohomology/representability-of-the-hilbert-functor.md),
  for representability by algebraic spaces in the isomorphism problem, not for boundedness
- [Algebraic stacks with trivial inertia are algebraic spaces](../../algebraic-stacks/artin-and-deligne-mumford-stacks/algebraic-stacks-with-trivial-inertia-are-algebraic-spaces.md)

## Expansion

Separate the lattice and determinant data, the relative Weil pairing and liftable integral levels,
then the formal smoothness and effective prorepresentability of the PEL deformation functor.
Further inputs are rigidity at neat level, descent, finiteness of the isomorphism spaces, the
étale version of Artin's criterion and the bounded Hilbert scheme construction in §2.3.4 of the
revision.

## Sources

- K.-W. Lan, [*Arithmetic compactifications of PEL-type Shimura varieties*](https://www.kwlan.org/articles/cpt-PEL-type-thesis.pdf),
  Harvard PhD thesis, 2008, submitted version: §§1.2.1 and 1.2.5, Definitions 1.3.4.2, 1.3.5.1,
  1.3.6.1, 1.3.7.4 and 1.3.7.8, Remark 1.3.7.5, §1.4.1 (locally noetherian bases, Definition
  1.4.1.4 and Theorem 1.4.1.12), Corollary 7.2.3.10.
- K.-W. Lan, [*Arithmetic compactifications of PEL-type Shimura varieties*](https://www.kwlan.org/articles/cpt-PEL-type-thesis-revision.pdf),
  Harvard PhD thesis, 2008, revision of 14 March 2021: pp. xxv–xxvi, §§1.1.1, 1.1.4, 1.2.1
  and 1.2.5 (conventions and lattice data); Definitions 1.1.2.21, 1.3.1.15, 1.3.2.16, 1.3.3.1
  and 1.3.4.1, §§1.3.6–1.3.7 (especially Lemma 1.3.6.6), §5.2.4 before Corollary 5.2.4.5
  (conditions on the tuple); Definitions 1.4.1.1, 1.4.1.4 and 1.4.1.8, Theorem 1.4.1.11,
  Theorem 2.2.4.13, §§2.3.1–2.3.4, Convention A.7.3 and Theorem B.3.7 (representability);
  Condition 1.4.3.10, openings of §§6.2.1 and 6.4 and Chapter 7, Corollary 7.2.3.10
  (compactification hypotheses and quasi-projectivity).
- K.-W. Lan, [*Integral models of toroidal compactifications with projective cone decompositions*](https://www.kwlan.org/articles/cpt-ram-nbl.pdf),
  IMRN 2017, no. 11, 3237–3280, author's corrected compilation, opening of §2
  (the base for $T=\varnothing$).
