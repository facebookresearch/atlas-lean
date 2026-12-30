# Dominant morphisms of integral schemes are injective on local rings

Let $X$ and $Y$ be integral schemes and let $f \colon X \to Y$ send the generic point of $X$ to
that of $Y$; for integral schemes this holds exactly when $f$ is dominant. Then, at every point
$x \in X$, the map of local rings $\mathcal{O}_{Y,f(x)} \to \mathcal{O}_{X,x}$ induced by $f$ is
injective.

## Depends on

None among the pages.

## Proof depends on

- [Irreducible components through a point and minimal primes](../../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/exists-equiv-minimal-primes-stalk-and-ex.md):
  with $y = f(x)$, both $\mathcal{O}_{X,x}$ and $\mathcal{O}_{Y,y}$ are integral domains, and
  their zero ideals are the primes lying over the generic points of $X$ and $Y$, the only
  irreducible components. The spectrum of each local ring maps injectively onto the points
  specializing to its point, compatibly with $f$. So the preimage of the zero ideal of
  $\mathcal{O}_{X,x}$ lies over the generic point of $Y$ and is the zero ideal of
  $\mathcal{O}_{Y,y}$. That preimage is the kernel of the local ring map.

## Sources

- The Stacks project, Lemma 29.8.8 (Tag 0CC1), <https://stacks.math.columbia.edu/tag/0CC1>:
  the equivalence of (1) and (2), and the implication from (2) to (6). Its proof matches the
  points specializing to a given point with the primes of its local ring (Schemes, Lemma 26.13.2).
