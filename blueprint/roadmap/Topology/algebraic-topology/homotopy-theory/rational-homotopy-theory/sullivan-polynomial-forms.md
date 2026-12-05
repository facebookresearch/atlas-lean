# Sullivan’s polynomial differential forms

For a simplicial set K, A_PL(K) is the commutative cochain algebra of compatible polynomial differential forms on its simplices. On Δ^m the algebra is Q[t_0,…,t_m,dt_0,…,dt_m]/(Σt_i−1,Σdt_i), with |t_i|=0, |dt_i|=1 and d(t_i)=dt_i. For a space X use its singular simplicial set. This is a contravariant functor from spaces to commutative differential graded Q-algebras.

## Proof sketch

The polynomial/exterior simplex algebra has a differential compatible with the two barycentric relations. Affine pullbacks preserve its unit, grading and differential and satisfy the simplex identities. Assemble this system on K and take compatible global sections in each cochain degree. Componentwise algebra operations give the commutative cochain algebra, and reindexing gives its contravariant functor. Applying the singular simplicial-set functor gives the stated construction for spaces.

## Depends on

- [The simplex polynomial algebra](sullivan-model-constructions/polynomial-forms-and-realization/simplex-forms/rational-simplex-form-algebra.md)
- [The polynomial-form system](sullivan-model-constructions/polynomial-forms-and-realization/simplex-forms/polynomial-simplex-coefficient-system.md)
- [Simplicial sets](../../../simplicial-homotopy-theory/simplicial-set.md)

## Proof depends on

- [Global section algebras](sullivan-model-constructions/polynomial-forms-and-realization/cochain-systems/global-sections-cochain-algebra.md)
- [Pullback of simplex systems](sullivan-model-constructions/polynomial-forms-and-realization/cochain-systems/simplex-system-pullback.md)

## Sources

- Dennis Sullivan, *Infinitesimal computations in topology*, IHÉS 47 (1977), 269–331 — [published source](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §§7–8, pp296–303.
- Stephen Halperin, *Lectures on minimal models*, Mémoires de la SMF (N.S.) 9–10 (1983) — [published source](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), §§12.19–12.42, 13.1–13.12 and Theorem14.18, pp153–186.
