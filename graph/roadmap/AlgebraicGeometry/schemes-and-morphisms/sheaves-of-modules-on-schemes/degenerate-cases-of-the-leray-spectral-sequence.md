# Degenerate cases of the Leray spectral sequence

Let $f : X \to Y$ be a morphism of ringed spaces, and let $\mathcal{F}$ be an
$\mathcal{O}_X$-module.

1. If $R^q f_*\mathcal{F} = 0$ for every $q > 0$, then for every $p \geq 0$,

   $$
   H^p(X, \mathcal{F}) = H^p(Y, f_*\mathcal{F}).
   $$

2. If $H^p(Y, R^q f_*\mathcal{F}) = 0$ for every $q \geq 0$ and every $p > 0$,
   then for every $q \geq 0$,

   $$
   H^q(X, \mathcal{F}) = H^0(Y, R^q f_*\mathcal{F}).
   $$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove that for a morphism of ringed spaces $f : X \to Y$ and a bounded below complex $\mathcal{F}^\bullet$ of $\mathcal{O}_X$-modules there is a spectral sequence with $E_2^{p,q} = H^p(Y, R^q f_*\mathcal{F}^\bullet)$ converging to $H^{p+q}(X, \mathcal{F}^\bullet)$ (Stacks Project, Tag 01F2).
- Define a morphism of ringed spaces (Stacks Project, Tag 0091).
- Define an $\mathcal{O}_X$-module on a ringed space (Stacks Project, Tag 0077).
- Define the direct image $f_*$ of modules (Stacks Project, Tag 0095).
- Define the higher direct images $R^q f_*$ (Stacks Project, Tag 01DZ).
- Define sheaf cohomology $H^p(X, \mathcal{F})$ (Stacks Project, Tag 01DZ).

## Sources

- The Stacks Project, [Tag 01F4](https://stacks.math.columbia.edu/tag/01F4).
