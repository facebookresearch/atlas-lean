# Restriction and Kan extension characterize Poincaré–Verdier sequences

For Poincaré functors (f,η):(C,Q)→(D,Φ) and (p,ϑ):(D,Φ)→(E,Ψ) with zero composite, the sequence is Poincaré–Verdier exactly when C→D→E is a raw Verdier sequence, η:Q→f^*Φ is an equivalence, and ϑ exhibits Ψ as the left Kan extension p_!Φ along $p^{\mathrm{op}}$. Equivalently the induced p_!Φ→Ψ is invertible.

## Proof sketch

Compute the fibre and cofibre squares in $Cat_{h}$, where Poincaré limits and colimits are detected. In the fibre calculation f^*p^*Ψ is zero, so exactness reduces to η being invertible. In the cofibre calculation p_!f_!Q is zero, so exactness reduces to p_!Φ→Ψ being invertible. Combine the two conditions.

## Depends on

- [Poincaré–Verdier sequences](poincare-verdier-sequence.md)
- [Poincaré categories are closed under limits and colimits](../poincare-category-constructions/poincare-category-limits-colimits.md)
- [Exact Kan extension of quadratic and bilinear structures](../stable-completions/quadratic-left-kan-extension.md)

## Proof depends on

- [Limits and colimits of hermitian categories](../poincare-category-constructions/hermitian-category-limits-colimits.md)

## Expansion

1. Compute the form pulled back to the raw kernel.
2. Calculate the form on the quotient by left Kan extension.
3. Use the two form equivalences to compare the fibre and cofibre squares.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1. — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proposition 1.1.4 with proof, p. 17.
