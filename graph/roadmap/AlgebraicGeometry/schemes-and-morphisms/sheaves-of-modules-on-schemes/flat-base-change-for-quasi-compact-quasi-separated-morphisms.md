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
$\mathcal{F}' = (g')^*\mathcal{F}$ be its pullback. Assume that $g$ is [flat](../flat-morphism-of-schemes.md) and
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

- [Flat morphisms of schemes](../flat-morphism-of-schemes.md)

## Proof depends on

- [Tensoring with a flat module preserves exactness](../../../RingTheory/modules/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md)
- [The Čech complex of a presheaf](../../../CategoryTheory/sites-and-sheaves/cech-complex-of-a-presheaf.md)

## Expansion

- Prove that for an open covering $\mathcal{U}$ of a scheme $X$ whose finite intersections $U_{i_0 \ldots i_p}$ are all affine and a quasi-coherent $\mathcal{F}$, $\check{H}^p(\mathcal{U}, \mathcal{F}) = H^p(X, \mathcal{F})$ for all $p$ (Stacks Project, Tag 01XD).
- Prove that for an affine morphism $f : X \to S$ and a quasi-coherent $\mathcal{F}$, $g^* f_*\mathcal{F} = f'_*(g')^*\mathcal{F}$ for every base change $g : S' \to S$ (Stacks Project, Tag 02KG).
- Prove that for an open covering $\mathcal{U}$ of a ringed space $U$ and an $\mathcal{O}_U$-module $\mathcal{F}$ there is a spectral sequence with $E_2^{p,q} = \check{H}^p(\mathcal{U}, \underline{H}^q(\mathcal{F}))$ converging to $H^{p+q}(U, \mathcal{F})$ (Stacks Project, Tag 01ES).
- Prove that for a quasi-compact and quasi-separated morphism $f : X \to S$ and a quasi-coherent $\mathcal{F}$ the modules $R^p f_*\mathcal{F}$ are quasi-coherent (Stacks Project, Tag 01XJ).
- Define a morphism of schemes (Stacks Project, Tag 01IJ).
- Define a cartesian square of schemes (Stacks Project, Tag 01JW).
- Define an $\mathcal{O}_X$-module on a scheme (Stacks Project, Tag 0077).
- Define a quasi-coherent module (Stacks Project, Tag 01BE).
- Define the pullback of modules (Stacks Project, Tag 0095).
- Define a quasi-compact morphism (Stacks Project, Tag 01K3).
- Define a quasi-separated morphism (Stacks Project, Tag 01KK).
- Define the higher direct images $R^i f_*$ (Stacks Project, Tag 01DZ).
- Define the base change map (Stacks Project, Tag 02N7).
- Define the affine scheme $\operatorname{Spec}(A)$ associated to a ring $A$ (Stacks Project, Tag 01HW).
- Define sheaf cohomology $H^i(X, \mathcal{F})$ (Stacks Project, Tag 01DZ).
- Define the tensor product of modules over a ring (Stacks Project, Tag 00CV).

## Sources

- The Stacks Project, [Lemma 30.5.2, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH).
