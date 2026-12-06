# Oplax evaluation supplies the full higher universal trace map

Let $n\geq1$ and let $B$ and $C$ be symmetric monoidal $(\infty,n)$-categories.
Write $\Omega C=C(1,1)$ and let $\iota_r$ keep only invertible cells above degree
$r$. Looping and evaluation (HSS (2.7) and (2.8)), with the monoidal lift (2.10),
give a map, natural in $B$,

$$
\iota_0\Omega B\longrightarrow
\operatorname{Map}^{\otimes}\bigl(
\iota_{n-1}\operatorname{Fun}^{\mathrm{oplax}}_{\otimes}(B,-),\Omega\bigr).
$$

The target is the mapping space in the functor category from symmetric monoidal
$(\infty,n)$-categories to symmetric monoidal $(\infty,n-1)$-categories.
For $W=\mathrm{Fr}^{\mathrm{rig}}(S^1)$, $\Omega W$ is a space and the map becomes
$S^1$-equivariant:

$$
\Omega W\longrightarrow\operatorname{Map}^{\otimes}(\operatorname{Aut},\Omega).
$$

It sends the universal walking-automorphism trace to the restriction of the
symmetric monoidal higher trace to $\operatorname{Aut}$.

## Proof sketch

In the complete $n$-fold Segal presentation, the $\mathbf{k}$-space of the oplax
functor object is the derived space of (monoidal) maps $B\to\operatorname{Lax}_{\mathbf{k}}(C)$;
the latter object is defined by the Gray computads $\Theta^{\mathbf{k};\boldsymbol\ell}$.
For an $(n-1)$-tuple $\mathbf{k}$, looping takes a map at level $(\mathbf{k},0)$ to
a map $\Omega B\to\Omega\operatorname{Lax}_{\mathbf{k},0}(C)$. Proposition 2.6
identifies the target with $\operatorname{Lax}_{\mathbf{k}}(\Omega C)$: collapsing
source and target copies of $\Theta^{\mathbf{k}}$ in the Gray computad gives the
unreduced suspension of $\Theta^{\mathbf{k};\boldsymbol\ell}$ (Lemma 2.5), so
fixing both endpoints to the tensor unit gives precisely the corresponding
hom-object. The identification is natural in the structural inclusions of the
computads. This gives (2.7). For (2.8), evaluate at an object of $B$ in each
degree, using $\operatorname{Lax}_{\mathbf{k}}(C)_{(0)}=C_{\mathbf{k}}$.
Evaluating the looped map at an object of $\Omega B$ now gives a transformation
natural in $C$ and in the parameter $B$.

These functors preserve finite products. The finite-pointed-set diagram
$\widetilde C\langle r\rangle\langle s\rangle=C\langle rs\rangle$ of (2.10)
applies the transformation at every symmetric monoidal $\widetilde C\langle r\rangle$;
the Segal maps identify its output with the corresponding product diagrams.
This is the symmetric monoidal lift. For $B=W$, precomposition defines the
circle action on $\operatorname{Aut}$; naturality in $B$ is exactly compatibility
of evaluation with precomposition and the induced action on the transformation
space. The inclusion $B\mathbb N\to B\mathbb Z$ sends the universal endomorphism
to the universal automorphism, and symmetric monoidal functors preserve its
duality trace. This gives the stated value on $z$. The construction does not
identify the full higher endomorphism functor with an ordinary representable.

## Depends on

- [Accessible dualizable-object functors and free rigid adjoints](free-rigid-accessible-adjoint-application.md)
- [Coherent infinity-group actions on spaces](coherent-group-action-on-space.md)
- [The walking circle action preserves the universal trace component](walking-circle-action-and-component-stability.md)
- [Higher functor objects, evaluation and maximal cores](../../../development-route/complete-segal-semantics/functor-objects-cores.md)
- [Symmetric monoidal infinity-n-category](../../../cobordism-hypothesis/symmetric-monoidal-infinity-n-category.md)
- [Functorial symmetric monoidal higher trace](../../functorial-higher-trace.md)

## Expansion

Separate the Gray-computad suspension and hom-object comparison, the maps
in each Segal degree, naturality in both variables and the monoidal promotion.
Then identify the evaluation of the universal automorphism trace, with its
coherent circle equivariance, without restricting the target dimension.

## Sources

- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), [DOI](https://doi.org/10.1016/j.aim.2017.01.008), [author edition](https://arxiv.org/pdf/1511.03589v3), §2.2, Lemma 2.5, Proposition 2.6, (2.7), (2.8), (2.10), Definitions 2.9 and 2.11, and Theorem 2.14 proof, pp. 9–14.
