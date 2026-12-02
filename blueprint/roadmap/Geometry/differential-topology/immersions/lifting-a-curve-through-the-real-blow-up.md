# Lifting an immersed curve through a real projective blow-up

A plane curve can pass through the origin twice and leave two different points above it. For example, take

$$
\gamma(t)=(t^2-1,\ t(t^2-1)),\qquad t\in\mathbb R.
$$

Away from $t=\pm1$ its line through the origin has slope $t$. Thus the two missing slopes are $-1$ and $1$, even though both missing **positions** are zero. The construction uses a line, not a ray: approaching along opposite vectors gives the same projective point.

Let $n\ge1$. Write $[v]=\mathbb Rv$ for $v\ne0$, and give the incidence set

$$
E_n=\{(x,L)\in\mathbb R^n\times\mathbb{RP}^{n-1}:x\in L\}
$$

the subspace topology. The blow-down is $b(x,L)=x$. Let $I$ be a nondegenerate real interval and $\gamma:I\to\mathbb R^n$ a $C^k$ curve, $1\le k\le\infty$, with $\gamma'(t)\ne0$ everywhere. At an included endpoint use the restriction of a local $C^k$ extension. There is a **unique continuous lift over the same parameter**, $b\circ\widetilde\gamma=\gamma$. Off $Z=\gamma^{-1}(0)$ it is $C^k$; across $Z$ it is at least $C^{k-1}$, and smooth if $\gamma$ is smooth. For $k\ge2$ it is an immersion. It is injective exactly when $\gamma$ is injective on $I\setminus Z$ and the lines $[\gamma'(s)]$, $s\in Z$, are pairwise distinct. Here *simple* means injective as a parametrised curve, not necessarily embedded for noncompact $I$.

## Proof

Choose a projective chart where coordinate $i$ of the line is nonzero. The line has a unique generator $v$ with $v_i=1$; write $z_j=v_j$ for $j\ne i$. Incidence is the graph $x_j=x_i z_j$. Subtracting $x_i z_j$ from each of those ambient coordinates straightens the graph. Hence $(a,z)$, with $a=x_i$, are analytic coordinates on the actual subset, of dimension $1+(n-1)=n$. In them the projection to lines is the trivial line with signed fibre coordinate $a$; the exceptional fibre of **blow-down** is the zero section $a=0$. Its identification with projective space is by the second projection, not by $b$. Off it $b$ has analytic inverse $x\mapsto(x,[x])$, since the line coordinates are ratios $x_j/x_i$. For $n=1$ there is just one line and $b$ is the identity in these coordinates.

In the plane the map $(u,a)\mapsto(au,[u])$ from $S^1\times\mathbb R$ identifies exactly $(u,a)\sim(-u,-a)$. A local unit generator of each line gives a smooth inverse into the quotient. One trip around $\mathbb{RP}^1$ reverses the signed fibre coordinate: $E_2$ is the full, noncompact Möbius line, without boundary. For $R>0$, the inverse image under $b$ of the centred closed disc $\|x\|\le R$ is a compact Möbius band: in the quotient model it is given by $|a|\le R$.

The lift is forced off $Z$. At $s\in Z$ factor the position vector using the extended secant

$$
q_s(t)=\frac{\gamma(t)-\gamma(s)}{t-s}\quad(t\ne s),\qquad q_s(s)=\gamma'(s).
$$

By the definition of derivative this is continuous at $s$. A coordinate $q_{s,i}(s)$ is nonzero and stays nonzero nearby. Thus $s$ is an isolated zero, and for nearby $t\ne s$ the unique line is $[\gamma(t)]=[q_s(t)]$. Its coordinates $q_{s,j}/q_{s,i}$ extend with value $\gamma'_j(s)/\gamma'_i(s)$. This constructs the lift at $s$ as $(0,[\gamma'(s)])$. The complement of the isolated zeros is dense in the interval, even at its included endpoints; two continuous lifts to the Hausdorff incidence space agreeing there agree everywhere.

For the precise differentiability, apply the fundamental theorem of calculus along the segment in the **parameter**:

$$
q_s(t)=\int_0^1\gamma'\big(s+h(t-s)\big)\,dh.
$$

This includes $t=s$. Each of the first $k-1$ parameter derivatives is obtained by integrating $h^m\gamma^{(m+1)}(s+h(t-s))$ for the corresponding order $m$; the integrands are continuous on a local compact parameter rectangle. This gives all orders for smooth input. It does not require a single intermediate time working in all vector coordinates. Quotients by the nonvanishing $i$th component have the same regularity. When the lift is differentiable, the derivative of its signed coordinate $a(t)=\gamma_i(t)$ at $s$ is nonzero: the lift meets the zero section with nonzero normal velocity. At an interior zero it crosses transversely. At an included endpoint this is a one-sided derivative, or equivalently the derivative of the local extension; the curve need not cross on its domain. Off that section immersion follows from the local diffeomorphism $b$. Finally points over zero cannot equal points over a nonzero vector. For two nonzero visits equality is exactly equality downstairs, and for two zero visits it is exactly equality of the two tangent **lines**, even for oppositely oriented velocities.

In the opening example the velocity $(2t,3t^2-1)$ never vanishes. The whole lift in the first-coordinate chart is $t\mapsto(t^2-1,t)$, including both crossings. Conversely, the finite-order loss is real: in the plane put $\gamma(t)=(t,t|t|^{k-1+\alpha})$ for a positive integer $k$ and $0<\alpha<1$. The second coordinate and its derivatives through order $k$ extend at zero with value zero (on each side the order-$m$ derivative is $O(|t|^{k+\alpha-m})$). The first coordinate makes the curve regular. Its lifted slope is $|t|^{k-1+\alpha}$, whose $(k-1)$st derivative on $t>0$ is a nonzero multiple of $t^\alpha$, with value zero at the origin. Its right difference quotient there is a nonzero multiple of $t^{\alpha-1}$ and has no finite limit. Thus the lift need not have a $k$th derivative at zero; for $k=1$ it need not even be differentiable.

This is not path lifting for a covering. In dimension at least two the continuous path which arrives at zero along the first axis and leaves along the second has incompatible projective limits. For $n\ge2$, even a regular curve starting at zero cannot be lifted with an arbitrary initial line. A regular change of parameter, on the other hand, multiplies the velocity at a crossing by a nonzero scalar and leaves the lifted line unchanged.

## Depends on

- [Projective space as the antipodal quotient of the unit sphere](../../../Topology/continua-infinite-dimensional/topology-of-infinite-dimensional-banach-and-hilb/projective-hilbert-space.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Smoothness of fixed-interval integrals](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md)
- [Injective differential gives an immersion](immersion-at-of-injective-mfderiv.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*, ENS 2006–07, E.70, pp. 85–86](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=85), with [indications, pp. 91–92](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=91). Under injectivity away from zero and noncollinearity of the velocities at distinct zero visits, E.70(4) asks for a unique continuous simple lift of a smooth regular curve. The indications prescribe the tangent line at a zero, use density for uniqueness and use both separation hypotheses for simplicity. The signed secant limit repairs the vector mean-value step. The sharp bound at every finite order, the nonzero normal derivative and the necessary-and-sufficient branch-separation criterion are the refinements worked out here.
- The finite-order reduction is the one-parameter case of [Hadamard's lemma in integral form](https://github.com/facebookresearch/atlas-lean/blob/ec59648309e0f58e895c31a369f6b8350e1161b0/MathlibExt/Analysis/Calculus/HadamardLemma.lean#L75-L134), evaluated on the scalar $1$. For the continuous extension of a divided difference at its base point see [Mathlib, `continuousAt_dslope_same`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/DSlope.lean#L83-L90).
- For the real plane model and its closed-disc restriction see [Four-manifolds roadmap, Layer 6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/FourManifolds/README.md#L2586-L2612). No compact disc restriction is made here.
