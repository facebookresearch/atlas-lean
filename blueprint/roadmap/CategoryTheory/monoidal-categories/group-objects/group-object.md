# Group objects in a cartesian monoidal category

Let $\mathcal C$ be a cartesian monoidal category and $G$ an object of
$\mathcal C$. A **group object** equips $G$ with a monoid-object structure
$(m:G\times G\to G,e:1\to G)$ and an inverse morphism $j:G\to G$ with

$$
m\circ\langle j,\mathrm{id}_G\rangle=e\circ !_G,
\qquad m\circ\langle\mathrm{id}_G,j\rangle=e\circ !_G.
$$

The inherited monoid laws are associativity and the two unit laws. Thus for
all generalized elements $a,b,c:T\to G$, with a common parameter object,

$$
(ab)c=a(bc),\qquad ea=a=ae,\qquad j(a)a=e=aj(a).
$$

These laws are equalities of morphisms; no commutativity of multiplication,
ring object, KL axiom, microlinearity or manifold structure is assumed.
This is the unbundled structure `CategoryTheory.GrpObj G`.

## Sources

- Mathlib, [`CategoryTheory.GrpObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Grp.lean#L43 "CategoryTheory.GrpObj"), `Mathlib.CategoryTheory.Monoidal.Grp`, at pinned v4.36.0 revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; the inverse fields are lines 45–47.
