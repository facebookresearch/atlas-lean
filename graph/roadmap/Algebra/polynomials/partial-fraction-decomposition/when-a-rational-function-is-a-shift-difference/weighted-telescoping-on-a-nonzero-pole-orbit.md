# Weighted telescoping on a nonzero pole orbit

Let $E$ be a field, let $q\in E^\times$ have infinite order and fix
$\beta\in E^\times$ and an integer $j\ge1$. For a finitely supported sequence
$c:\mathbb Z\to E$, put

$$
H_c(x)=\sum_{\ell\in\mathbb Z}\frac{c_\ell}{(x-q^\ell\beta)^j},\qquad
W(c)=\sum_{\ell\in\mathbb Z} q^{-\ell j}c_\ell.
$$

There is a finitely supported $d:\mathbb Z\to E$ with $H_c(x)=H_d(qx)-H_d(x)$
if and only if $W(c)=0$. Equivalently one must solve
$c_\ell=q^{-j}d_{\ell+1}-d_\ell$ at every integer index. When solvable, the unique
finitely supported solution is

$$
d_\ell=q^{\ell j}\sum_{t<\ell}q^{-tj}c_t.
$$

Replacing $\beta$ by $q^s\beta$ and reindexing the same fractions multiplies the
weighted sum by $q^{sj}$, so vanishing is independent of the representative.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md)
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Mem torsion units iff exists mem roots Of Unity](../../../../GroupTheory/abelian-groups/units-of-a-field-modulo-roots-of-unity/mem-torsion-units-iff-exists-mem-roots-o.md)
- [Partial fractions in an algebra where the factors are invertible](../partial-fractions-in-an-algebra.md)

## Proof depends on

- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md): scaling moves the pole with index $\ell+1$ to the pole with index $\ell$.
- [Mem torsion units iff exists mem roots Of Unity](../../../../GroupTheory/abelian-groups/units-of-a-field-modulo-roots-of-unity/mem-torsion-units-iff-exists-mem-roots-o.md): infinite order makes the indexed poles distinct.

## Expansion

Check the two tails of the solution and the sign of the exponent in the reindexing
factor. Compare with the convention of Definition 2.7 and Lemma 2.9.

## Sources

For comparison see Shaoshi Chen and Michael F. Singer, *Residues and Telescopers
for Rational Functions*, arXiv:1203.4200v1, §2.3, Definition 2.7, p. 7 and Lemma 2.9, p. 8.
