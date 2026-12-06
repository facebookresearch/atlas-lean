# Vector fields and their bracket in a tangent category

Let $(\mathcal X,\mathbb T)$ be a [tangent category](tangent-structure.md) and $M$ an object.
A **vector field** on $M$ is a section of the projection, a morphism $w:M\to TM$ with
$p_M\circ w=1_M$; the set of vector fields on $M$ is written $\chi(M)$. It is a commutative
monoid under $w_1+w_2=+_M\circ\langle w_1,w_2\rangle$, with unit $0_M$, and for every
$f:M\to N$ and vector fields $w_1,w_2$ on $M$,
$T(f)\circ(w_1+w_2)=T(f)\circ w_1+T(f)\circ w_2$, the sum on the right being taken in the
additive bundle $p_N$, and $T(f)\circ0_M=0_N\circ f$.

The tangent category **has negatives** (is a *group tangent category*) if every additive bundle
$p_M$ is a commutative group in $\mathcal X/M$. The negations then form a natural transformation
$-:T\Rightarrow T$ with $p\circ(-)=p$ and $+\circ\langle1,-\rangle=0\circ p$, vector fields
have negatives $-\circ w$, and two morphisms into $T^2M$ with the same image under $p_{TM}$ can
be subtracted in the additive bundle $p_{TM}$.

**The Lie bracket.** Suppose the tangent category has negatives and let $w_1,w_2\in\chi(M)$.
The morphism

$$
f=T(w_2)\circ w_1\;-_{TM}\;c_M\circ T(w_1)\circ w_2:M\longrightarrow T^2M
$$

is defined, since both terms have image $w_2$ under $p_{TM}$, and it satisfies
$T(p_M)\circ f=0_M\circ p_M\circ p_{TM}\circ f$. By the universality of the vertical lift there is
a unique $\{f\}:M\to TM$ with
$f=T(+_M)\circ\langle\ell_M\circ\{f\},\,0_{TM}\circ p_{TM}\circ f\rangle$; equivalently, $f$
factors uniquely through $v_M:T_2M\to T^2M$, and $\{f\}$ is the first component of the factorization.
The **Lie bracket** of $w_1$ and $w_2$ is

$$
[w_1,w_2]=\{f\}:M\longrightarrow TM ,
$$

and it is again a vector field on $M$.

In the tangent category of smooth manifolds the vector fields are the usual ones and this
bracket corresponds to the usual Lie bracket of vector fields; it likewise corresponds to the
bracket of vector fields in synthetic differential geometry.

## Depends on

- [Tangent structures and tangent categories](tangent-structure.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, doi:10.1007/s10485-013-9312-0:
  Definition 3.1 and Proposition 3.2(i)–(ii) (vector fields and their addition), §3.3 (tangent
  categories with negatives), Lemma 2.12(i) (the operation $\{-\}$), Lemma 3.13 and
  Definition 3.14 (the bracket), Theorem 3.17(i) (the bracket is a vector field), and the remark
  closing §3.4 on the classical and synthetic cases.
  [Authors' copy](https://www.reluctantm.com/gcruttw/publications/sman3.pdf).
- J. R. B. Cockett and G. S. H. Cruttwell, *The Jacobi identity for tangent categories*, Cahiers de
  Topologie et Géométrie Différentielle Catégoriques 56 (2015), no. 4, 301–316, Definitions 2.8
  and 2.9.
  [Published version](https://cahierstgdc.com/wp-content/uploads/2017/05/CockettCruttwell.pdf).
- J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), exp. no. 3, JR1–JR11, §3, where
  the bracket is introduced following Kolář.
  [Numdam](http://www.numdam.org/item/DIA_1984__12__A3_0/).
