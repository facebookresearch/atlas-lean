# The explicit bounded-perturbation JLO transgression

Let D_s=D+sV, s∈[0,1], with V bounded self-adjoint and odd on an even all-times theta-summable triple, and fixed unital Banach-algebra representation with bounded commutators. Write c_j^s=[D_s,π(a_j)]. For odd n define η_n^s(a_0,…,a_n)=Σ_(j=0)^n(−1)^(j+1)⟨π(a_0),c_1^s,…,c_j^s,V,c_(j+1)^s,…,c_n^s⟩_(D_s), where the bracket uses the (n+1)-simplex. Then d JLO_(2m)^s/ds=bη_(2m−1)^s+Bη_(2m+1)^s, with η_−1=0.

## Proof sketch

Differentiate each commutator, giving [V,π(a_j)], and each heat factor, giving the form-Duhamel insertion −(D_sV+VD_s). Expand bη and Bη; Leibniz supplies the commutator derivatives, while the adjacent simplex-boundary terms supply these Duhamel insertions. The insertion signs are fixed by Bη_1(a)=−∫Tr(Γπ(a)e^−tD_s²(D_sV+VD_s)e^−(1−t)D_s²)dt, exactly dJLO_0/ds. Heat-bracket bounds justify all unbounded products and differentiation. Each η_n has norm at most Tr(e^−D_s²)C_0 C_1(s)^n||V||/n!, so the entire bounds are uniform.

## Depends on

- [The even JLO cochains](even-jlo-cocycle.md)
- [Entire normalized cyclic cochains](entire-cyclic-cochain-complex.md)
- [Scaled JLO heat brackets](jlo-heat-bracket.md)

## Proof depends on

- [Heat-bracket bounds for JLO transgression](jlo-heat-bracket-bounds.md)
- [Trace-norm heat Duhamel differentiation](theta-heat-duhamel-bounded-perturbation.md)
- [The entire JLO cocycle and its factorial bound](jlo-entire-cocycle-estimate.md)
- [Theta summability under bounded self-adjoint perturbation](../../spectral-triples/summability-and-index-pairings/bounded-perturbation-theta-summability.md)

## Sources

- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), IV §8 Theorem 21 and displayed heat-commutator identities, pp.416–417; the explicit insertion calculation supplies this perturbation variant.
- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), §6.2 transgression pattern, Lemma 6.7, p.108, compared with the separately justified all-times heat calculation.
