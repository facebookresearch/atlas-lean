# Mordell–Weil theorem for elliptic curves over number fields

If `K` is a number field and `W : WeierstrassCurve K` is elliptic, then the abelian group
`WeierstrassCurve.Projective.Point W` is finitely generated. Source: L. J. Mordell, Proc. Camb.
Phil. Soc. 21 (1922) and A. Weil, L'arithmétique sur les courbes algébriques, Acta Math. 52
(1929), 281–315, DOI 10.1007/BF02592688; Silverman, AEC; Lean states elliptic-curve
specialization via `WeierstrassCurve` while general theorem is for abelian varieties over number
fields.

Proof: Complete 2-descent over the splitting field of the 2-torsion cubic, followed by Mathlib's
height descent lemma; see Silverman, AEC, Ch. VIII.
