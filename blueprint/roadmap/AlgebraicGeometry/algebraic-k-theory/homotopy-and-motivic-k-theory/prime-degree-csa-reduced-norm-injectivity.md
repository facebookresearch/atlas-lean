# Reduced norm on prime-degree K1

For a central simple algebra A of prime degree ell over a characteristic-zero field k,
the reduced norm $\operatorname{Nrd}:K_1(A)\to k^\times$ is injective, equivalently
SK_1(A)=0.

## Proof sketch

Reduce by Morita invariance to a division algebra D of degree ell. For a
reduced-norm-one alpha choose a maximal separable subfield containing it and a finite
Galois normal closure. Pass to the fixed field F of an ell-Sylow subgroup, of degree q
prime to ell. The resulting maximal subfield is cyclic of degree ell; Hilbert 90 and
Skolem–Noether express alpha as a commutator after extension to F. The determinant
transfer gives alpha^q in the commutator subgroup over k, while extension to an
ell-degree splitting field gives alpha^ell there. Bezout for (q,ell)=1 kills its K1
class. Only the independently valid prime-index argument is used, not the paper’s
broader claimed all-index conclusion.

## Depends on

- [The first algebraic K-group of a ring](../../../RingTheory/algebraic-k-theory/constructions/ring-k-one.md)

## Proof depends on

- [Hilbert's Theorem 90 for the multiplicative group](../../../FieldTheory/galois-theory/multiplicative-hilbert-s-theorem-90.md)

## Expansion

- Standard central-simple algebra background used by the checked prime-index proof: maximal separable subfields, prime-to-degree invariance of index, Skolem–Noether; Morita/Dieudonné K1 and determinant transfer. These are ambient algebraic inputs, not omitted motivic or norm-residue induction theorems.

## Sources

- Kodama, “On the commutator group of normal simple algebra, ” Memoirs of the Faculty of Science, Kyushu University, Series A 10 (1956), 141–149 — [checked edition](https://doi.org/10.2206/kyushumfs.10.141), Lemmas 3–4, printed pp.143–144; Lemma 7 and §3 case (i), printed pp.145–146; page images checked.
- Weibel, The K-book: An Introduction to Algebraic K-theory, Graduate Studies in Mathematics 145 (2013) — [checked edition](https://bookstore.ams.org/gsm-145/), Chapter III §1.2: reduced norm, SK1 and Wang squarefree-index statement.
- Haesemeyer–Weibel, The Norm Residue Theorem in Motivic Cohomology, Annals of Mathematics Studies 200 (2019), ISBN 9780691181820 — [checked edition](https://press.princeton.edu/books/hardcover/9780691181820/the-norm-residue-theorem-in-motivic-cohomology), Proposition 1.25, exact prime-degree norm input.
