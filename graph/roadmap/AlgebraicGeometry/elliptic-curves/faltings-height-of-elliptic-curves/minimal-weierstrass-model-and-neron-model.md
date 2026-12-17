# Minimal Weierstrass models and the identity component of the Néron model

Let $R$ be a discrete valuation ring with fraction field $K$, let $E$ be an elliptic curve over $K$,
and let

$$W : \; y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6, \qquad a_1, \dots, a_6 \in R,$$

be a Weierstrass equation of $E$ that is minimal: the valuation of its discriminant $\Delta_W$ is the
least among the Weierstrass equations of $E$ with coefficients in $R$. Let
$\mathcal{W} \subset \mathbb{P}^2_R$ be the closed subscheme defined by the homogenized equation,
$\mathcal{W}^{\mathrm{sm}}$ its open subscheme of points at which $\mathcal{W}$ is smooth over $R$,
$\mathcal{E}$ the [Néron model](../../abelian-varieties/neron-model.md) of $E$ over $R$, with zero section
$\varepsilon$, and $\mathcal{E}^0$ the open subgroup scheme of $\mathcal{E}$ obtained by removing the
non-identity components of its special fibre.

**Theorem.**

1. The morphism $\mathcal{W}^{\mathrm{sm}} \to \mathcal{E}$ that extends the identity of $E$, given by
   the Néron mapping property, factors through $\mathcal{E}^0$ and is an isomorphism
   $\mathcal{W}^{\mathrm{sm}} \cong \mathcal{E}^0$.
2. $\mathcal{E}$ is proper over $R$, that is, $E$ has good reduction, if and only if $\Delta_W$ is a
   unit of $R$.
3. The [invariant differential](invariant-differential-of-a-weierstrass-equation.md)
   $\omega_W = dx / (2y + a_1 x + a_3)$ extends to a generator of the invertible sheaf
   $\Omega^1_{\mathcal{W}^{\mathrm{sm}}/R}$. Hence, through item 1, $\omega_W$ generates the
   $R$-module $\varepsilon^* \Omega^1_{\mathcal{E}/R}$ inside
   $\varepsilon^* \Omega^1_{\mathcal{E}/R} \otimes_R K = H^0(E, \Omega^1_{E/K})$.

## Depends on

- [Néron model of an abelian variety](../../abelian-varieties/neron-model.md), for the Néron model
  $\mathcal{E}$, its mapping property and good reduction
- [The invariant differential of a Weierstrass equation](invariant-differential-of-a-weierstrass-equation.md),
  for $\omega_W$

## Proof depends on

- [Néron model of an abelian variety](../../abelian-varieties/neron-model.md), for the existence of
  $\mathcal{E}$ and its mapping property, which gives the morphism of item 1
- [The invariant differential of a Weierstrass equation](invariant-differential-of-a-weierstrass-equation.md),
  for the invariant differential of $W$ and its behaviour under variable changes
- [Abstract integral Weierstrass model](../reduction-of-elliptic-curves/weierstrass-model.md)
- [An open immersion of presheafed spaces](../../../Geometry/ringed-spaces/open-immersions/open-immersions-of-presheafed-spaces/open-immersion.md)

## Expansion

- Prove that for an abstract integral Weierstrass model $X$ of $E$, with $R$-smooth locus $X^{\mathrm{sm}}$, the invertible sheaf $\Omega^1_{X^{\mathrm{sm}}/R}$ has a global generator (Conrad, 2015, Theorem 2.6).
- Prove that for an abstract integral Weierstrass model $X$ of $E$, with $R$-smooth locus $X^{\mathrm{sm}}$, $H^0(X^{\mathrm{sm}},\mathcal{O}_{X^{\mathrm{sm}}})=R$ (Conrad, 2015, Theorem 2.6, proof).
- Prove that for an abstract integral Weierstrass model $X$ of $E$, with $R$-smooth locus $X^{\mathrm{sm}}$, the $R$-module $H^0(X^{\mathrm{sm}},\Omega^1_{X^{\mathrm{sm}}/R})$ is free of rank one (Conrad, 2015, Theorem 2.6).
- Prove that on the affine part of $\mathcal{W}$, with $f=y^2+a_1xy+a_3y-x^3-a_2x^2-a_4x-a_6$, $f_x=a_1y-3x^2-2a_2x-a_4$ and $f_y=2y+a_1x+a_3$, the relation $f_x\,dx+f_y\,dy=0$ makes $\Omega^1_{\mathcal{W}^{\mathrm{sm}}/R}$ free on $dx$ where $f_y$ is a unit and free on $dy$ where $f_x$ is a unit, with $dx/f_y=-dy/f_x$ where both are units (not covered in Conrad, 2015, Sections 2 and 5).
- Prove that for integral Weierstrass models $\mathcal{W},\mathcal{W}'$ of $E$ with discriminants $\Delta,\Delta'$, the $R$-line of invariant differentials of $\mathcal{W}^{\mathrm{sm}}$ is contained in that of $\mathcal{W}'^{\mathrm{sm}}$ inside $H^0(E,\Omega^1_{E/K})$ if and only if $\operatorname{ord}(\Delta)\le\operatorname{ord}(\Delta')$, with equality of orders exactly when $\mathcal{W}$ and $\mathcal{W}'$ are isomorphic as models of $E$ (stated without proof in Conrad, 2015, Corollary 4.6, p. 11).
- Prove that there exists an integral [Weierstrass model](../reduction-of-elliptic-curves/weierstrass-model.md) $\mathcal{W}'$ of $E$ with an [open immersion](../../../Geometry/ringed-spaces/open-immersions/open-immersions-of-presheafed-spaces/open-immersion.md) $\mathcal{E}^0\hookrightarrow\mathcal{W}'^{\mathrm{sm}}$ extending the identity on $E$ (Conrad, 2015, Corollary 4.8, p. 12, as applied in the proof of Theorem 5.5, p. 14).
- Prove that an integral Weierstrass model $\mathcal{W}'$ of $E$ whose smooth locus contains $\mathcal{E}^0$ as an open subscheme, as models of $E$, is minimal (Conrad, 2015, proof of Theorem 5.5, pp. 14–15).
- Prove that the $R$-rational map $\mathcal{W}\dashrightarrow\mathcal{W}'$ induced by $\mathcal{W}^{\mathrm{sm}}\to\mathcal{E}^0\hookrightarrow\mathcal{W}'^{\mathrm{sm}}$ extends to an isomorphism when $\mathcal{W}'$ is minimal (Conrad, 2015, proof of Theorem 5.5, pp. 14–15).
- Prove that the special fibre of an integral Weierstrass model is smooth exactly when its Weierstrass discriminant is a unit of $R$ (not covered in Conrad, 2015, Example 5.3 and proof of Theorem 5.5).
- Prove that the smooth locus of a singular Weierstrass cubic over an algebraically closed field, with identity the point at infinity, is isomorphic as an algebraic group to $\mathbb{G}_a$ in the cuspidal case (not covered in Conrad, 2015, proof of Theorem 5.5).
- Prove that the smooth locus of a singular Weierstrass cubic over an algebraically closed field, with identity the point at infinity, is isomorphic as an algebraic group to $\mathbb{G}_m$ in the nodal case (not covered in Conrad, 2015, proof of Theorem 5.5).

## Sources

- B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
  <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>: Theorem 2.6 and Definition 2.7, p. 3 ($\Omega^1$ of the
  smooth locus of an abstract integral Weierstrass model is globally free, with generators unique up to $R^\times$);
  Example 5.3, p. 13 (good reduction of an elliptic curve is equivalent to its minimal Weierstrass models having unit
  discriminant); Theorem 5.5, p. 14 (the smooth locus of a minimal Weierstrass model is the identity component of the
  Néron model).
- A. Salch, "Talk 6: Stacks", Modular Forms Seminar, October 2018, <http://asalch.wayne.edu/talk_6_stacks.pdf>, p. 1
  (the invariant differential $\omega = dx/(2y + a_1 x + a_3)$ of a Weierstrass equation).
