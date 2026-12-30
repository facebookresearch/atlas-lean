# Under the torsion counts, an additive map that vanishes on Tate modules kills the `p`-power torsion

**Under the torsion counts, an additive map that vanishes on Tate modules kills the `p`-power
torsion.** Let `p` be a positive integer, `A` and `B` additive commutative groups, and suppose that
`#A[pⁿ] = (pⁿ)^r` for every `n`. For an additive map `f : A → B`, the induced map of Tate modules
`T_p f : T_p A → T_p B` (`MathlibExt.Algebra.Module.Torsion.TateModule.map`) is zero exactly when
`f` vanishes on `A[pⁿ]` for every `n`. The counts are a hypothesis: for abelian varieties they are
background from Milne (see the module documentation), not proved here.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), Lemma 10.6 with its proof, p. 45, for the step this theorem formalises; Milne's case of a prime `p` is a special case.
