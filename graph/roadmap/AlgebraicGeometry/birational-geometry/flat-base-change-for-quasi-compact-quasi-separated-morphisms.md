# Flat base change for quasi-compact quasi-separated morphisms

Consider a cartesian square of schemes with morphisms
$f : X \to S$, $g : S' \to S$, $g' : X' \to X$, and $f' : X' \to S'$:

$$
\begin{array}{ccc}
X' & \xrightarrow{g'} & X \\
{\scriptstyle f'}\downarrow & & \downarrow{\scriptstyle f} \\
S' & \xrightarrow{g} & S.
\end{array}
$$

Let $\mathcal{F}$ be a quasi-coherent $\mathcal{O}_X$-module, and let
$\mathcal{F}' = (g')^*\mathcal{F}$ be its pullback. Assume that $g$ is flat and
$f$ is quasi-compact and quasi-separated. For every $i \geq 0$:

1. The base change map is an isomorphism

   $$
   g^* R^i f_*\mathcal{F} \longrightarrow R^i f'_*\mathcal{F}'.
   $$

2. If $S = \operatorname{Spec}(A)$ and $S' = \operatorname{Spec}(B)$, then

   $$
   H^i(X, \mathcal{F}) \otimes_A B = H^i(X', \mathcal{F}').
   $$

## Depends on

None.

## Proof depends on

- [Tensoring with a flat module preserves exactness](../../RingTheory/modules/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md).
- [The Čech complex of a presheaf](../../CategoryTheory/sites-and-sheaves/cech-complex-of-a-presheaf.md).
- The comparison with quasi-coherent cohomology (Stacks Project, Lemma 30.2.6).
- The base change of the Čech complex (Stacks Project, proof of Lemma 30.5.2, Tag 02KH).
- The reduction to the separated case (Stacks Project, proof of Lemma 30.5.2, Tag 02KH, with Lemma 30.5.1).

## Expansion

- Define a morphism of schemes (Stacks Project, Tag 02KH).
- Define a cartesian square of schemes (Stacks Project, Tag 02KH).
- Define an $\mathcal{O}_X$-module on a scheme (Stacks Project, Tag 02KH).
- Define a quasi-coherent module (Stacks Project, Tag 02KH).
- Define the pullback of modules (Stacks Project, Tag 02KH).
- Define a flat morphism (Stacks Project, Tag 02KH).
- Define a quasi-compact morphism (Stacks Project, Tag 02KH).
- Define a quasi-separated morphism (Stacks Project, Tag 02KH).
- Define the higher direct images $R^i f_*$ (Stacks Project, Tag 02KH).
- Define the base change map (Stacks Project, Tag 02KH).
- Define the affine scheme $\operatorname{Spec}(A)$ associated to a ring $A$ (Stacks Project, Tag 02KH).
- Define sheaf cohomology $H^i(X, \mathcal{F})$ (Stacks Project, Tag 02KH).
- Define the tensor product of modules over a ring (Stacks Project, Tag 02KH).

## Sources

- The Stacks Project, [Lemma 30.5.2, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH).
