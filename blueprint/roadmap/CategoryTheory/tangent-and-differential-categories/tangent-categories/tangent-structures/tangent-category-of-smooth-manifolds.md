# Smooth manifolds form a tangent category

The category of finite-dimensional smooth manifolds and smooth maps is a
[tangent category](tangent-structure.md) whose tangent functor $T$ is the tangent bundle functor,
with the following structure:

- $p_M:TM\to M$ is the bundle projection, $0_M$ the zero section, and $+_M:T_2M\to TM$ the
  fibrewise addition of tangent vectors, where $T_nM$ is the $n$-fold fibre product of $TM$ over
  $M$ (the Whitney sum);
- $\ell_M:TM\to T^2M$ is the vertical lift and $c_M:T^2M\to T^2M$ the canonical flip of the second
  tangent bundle.

Over a chart domain $U\subseteq\mathbb R^n$, write a point of $TU\cong\mathbb R^n\times U$ as
$\langle a,x\rangle$, so that $T_2U\cong\mathbb R^n\times\mathbb R^n\times U$ and
$T^2U\cong\mathbb R^n\times\mathbb R^n\times\mathbb R^n\times U$. Then

$$
p\langle a,x\rangle=x,\qquad +\langle a_1,a_2,x\rangle=\langle a_1+a_2,x\rangle,\qquad
\ell\langle a,x\rangle=\langle a,0,0,x\rangle,\qquad c\langle d,a,b,x\rangle=\langle d,b,a,x\rangle,
$$

and the morphism $v_U$ of the universality of the vertical lift is
$\langle a_1,a_2,x\rangle\mapsto\langle a_1,0,a_2,x\rangle$. The canonical flip expresses the
symmetry of second partial derivatives, and the vertical lift the linearity of the derivative.
Each additive bundle $p_M$ is a bundle of commutative groups, so this tangent category has
negatives.

## Depends on

- [Tangent structures and tangent categories](tangent-structure.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, doi:10.1007/s10485-013-9312-0: §2.2,
  the canonical example after Definition 2.3; Corollary 6.26 with the remark following it, which
  obtains the category of finite-dimensional smooth manifolds as the total maps of the manifold
  completion of the join differential restriction category of smooth maps between Cartesian spaces;
  and Proposition 6.28 and Corollary 6.29, which identify the resulting tangent functor with the
  kinematic tangent bundle.
  [Authors' copy](https://www.reluctantm.com/gcruttw/publications/sman3.pdf).
- J. R. B. Cockett and G. S. H. Cruttwell, *The Jacobi identity for tangent categories*, Cahiers de
  Topologie et Géométrie Différentielle Catégoriques 56 (2015), no. 4, 301–316, Example 2.2, for
  the local formulas.
  [Published version](https://cahierstgdc.com/wp-content/uploads/2017/05/CockettCruttwell.pdf).
- R. Garner, *An embedding theorem for tangent categories*, Advances in Mathematics 323 (2018),
  668–687, doi:10.1016/j.aim.2017.10.039, Examples 2(i).
  [arXiv:1704.08386v3, the final journal version](https://arxiv.org/abs/1704.08386v3).
- J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), exp. no. 3, JR1–JR11, §2, where
  the axioms are first abstracted from this example.
  [Numdam](http://www.numdam.org/item/DIA_1984__12__A3_0/).
