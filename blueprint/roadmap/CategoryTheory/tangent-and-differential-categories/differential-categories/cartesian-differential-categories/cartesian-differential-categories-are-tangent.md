# Cartesian differential categories are tangent categories

Every [cartesian differential category](cartesian-differential-category.md) $\mathcal X$ is a
[cartesian tangent category](../../tangent-categories/tangent-structures/cartesian-tangent-category.md)
for the following tangent structure, written with generalized elements, where in a pair
$(v,x)\in TM$ the first component is the tangent vector and the second the base point:

- $TM=M\times M$ and $T(f)=\langle D[f],\,f\circ\pi_1\rangle$, that is,
  $T(f)(v,x)=(D[f]\,(v,x),\,f(x))$;
- $p_M=\pi_1:M\times M\to M$, and $T_nM=M^{n+1}$, the pullback power of $p_M$, with
  $(v_1,\ldots,v_n,x)$ the $n$ vectors and the common base point;
- $+_M(v_1,v_2,x)=(v_1+v_2,x)$ and $0_M(x)=(0,x)$;
- $\ell_M(v,x)=((v,0),(0,x))$;
- $c_M((v_1,v_2),(v_3,v_4))=((v_1,v_3),(v_2,v_4))$.

The morphism of the universality of the vertical lift is
$v_M(v_1,v_2,x)=((v_1,0),(v_2,x))$. Functoriality of $T$ is the chain rule, the naturality of
$+$ and $0$ is the additivity of $D[f]$ in its first argument, and the naturality of $\ell$ and
$c$ follows from axioms 6 and 7.

## Depends on

- [Cartesian differential categories](cartesian-differential-category.md)
- [Cartesian tangent categories](../../tangent-categories/tangent-structures/cartesian-tangent-category.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, doi:10.1007/s10485-013-9312-0,
  §4.2, Proposition 4.7 and its proof, with Proposition 4.2 for the form of axioms 6 and 7 used
  there.
  [Authors' copy](https://www.reluctantm.com/gcruttw/publications/sman3.pdf).
- J. R. B. Cockett and G. S. H. Cruttwell, *The Jacobi identity for tangent categories*, Cahiers de
  Topologie et Géométrie Différentielle Catégoriques 56 (2015), no. 4, 301–316, Example 2.5.
  [Published version](https://cahierstgdc.com/wp-content/uploads/2017/05/CockettCruttwell.pdf).
