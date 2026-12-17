# Piecewise affinity of the weight function on a proper sncd skeleton

Let $R$ be a complete discrete valuation ring with fraction field $K$, let $X$ be a connected smooth proper $K$-scheme, let $m\ge1$, and let $\omega$ be a nonzero rational $m$-pluricanonical form on $X$. Let $\mathcal X$ be a proper [sncd-model](sncd-model-and-its-berkovich-skeleton.md) of $X$ and $\operatorname{wt}_{\mathcal X,\omega}\colon\operatorname{Sk}(\mathcal X)\to\mathbb R$ the [weight function of $\omega$ on the skeleton](weight-function-of-a-pluricanonical-form.md). Then $\operatorname{wt}_{\mathcal X,\omega}$ is continuous, and each closed face of $\operatorname{Sk}(\mathcal X)$ is covered by finitely many polytopes whose vertices have rational barycentric coordinates and on each of which $\operatorname{wt}_{\mathcal X,\omega}$ is affine. Let $\xi$ be a generic point of an intersection of irreducible components of $\mathcal X_k$ and $\sigma$ its closed face. As a function of the barycentric coordinates of $\sigma$, the restriction of $\operatorname{wt}_{\mathcal X,\omega}$ to $\sigma$ is:

- concave if $\xi$ does not lie in the closure in $\mathcal X$ of the polar locus of $\omega$;
- convex if $\xi$ does not lie in the closure of the zero locus of $\omega$;
- affine if $\xi$ lies in neither closure.

## Depends on

- [Sncd-model and its Berkovich skeleton](sncd-model-and-its-berkovich-skeleton.md)
- [Weight function of a pluricanonical form on the Berkovich analytification](weight-function-of-a-pluricanonical-form.md)

## Proof depends on

None.

## Expansion

- Prove that for every Cartier divisor $D$ on $\mathcal X$ the function $x\mapsto v_x(D)$ is continuous on the set of $x\in\widehat{\mathcal X}_\eta$ whose image in $X$ is not in the support of $D$ (Mustață and Nicaise, 2015, Proposition 2.2.4 and its proof, p. 370).
- Prove that for every open subscheme $\mathcal U$ of $\mathcal X$, $\widehat{\mathcal U}_\eta=\operatorname{red}_{\mathcal X}^{-1}(\mathcal U_k)$ (used without proof in Mustață and Nicaise, 2015, proof of Proposition 2.2.4, p. 370, citing Berkovich, 1994, *Vanishing cycles for formal schemes*, §1).
- Prove that for every open subscheme $\mathcal U$ of $\mathcal X$, $\widehat{\mathcal U}_\eta$ is a closed analytic domain of $\widehat{\mathcal X}_\eta$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 2.2.4, p. 370).
- Prove that for every nonzero rational function $h$ on $X$, each closed face of $\operatorname{Sk}(\mathcal X)$ is covered by finitely many polytopes whose vertices have rational barycentric coordinates and on each of which $x\mapsto v_x(h)$ is affine (stated without proof in Mustață and Nicaise, 2015, Proposition 3.2.2 and its proof, p. 380).
- Prove that for every nonzero rational function $h$ on $X$ and every closed face $\sigma$ of $\operatorname{Sk}(\mathcal X)$ of a generic point $\xi$, the function $x\mapsto v_x(h)$ on $\sigma$, in barycentric coordinates, is concave if $\xi$ is not in the closure of the poles of $h$, convex if $\xi$ is not in the closure of the zeros of $h$, and affine if $\xi$ is in neither (Mustață and Nicaise, 2015, Proposition 3.2.2 and its proof, p. 380).
- Prove that if $\omega=h\,\omega_0$ with $h$ a nonzero rational function and $\omega_0$ a generator of the stalk of $\omega^{\otimes m}_{\mathcal X/R}$ at $\xi$, and $x_j=0$ are local equations at $\xi$ of the components $E_j$ through $\xi$, then $\operatorname{wt}_{\mathcal X,\omega}(x)=v_x\bigl(h\prod_jx_j^m\bigr)$ for every $x$ in the closed face of $\xi$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 4.4.3, p. 386).

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), §3.2.1, pp. 379–380, and Proposition 4.4.3 and its proof, p. 386.
