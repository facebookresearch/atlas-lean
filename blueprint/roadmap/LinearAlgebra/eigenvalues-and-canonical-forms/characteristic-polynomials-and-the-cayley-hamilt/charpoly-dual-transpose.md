# Characteristic polynomial of the transpose of an endomorphism of a finite free module

Let $A$ be a commutative ring, $M$ a free $A$-module of finite rank and $f \colon M \to M$ an
$A$-linear map. Let $M^{\vee} = \operatorname{Hom}_A(M, A)$, a free $A$-module of the same rank,
and let $f^{\vee} \colon M^{\vee} \to M^{\vee}$, $\psi \mapsto \psi \circ f$, be the transpose of
$f$ (`Module.Dual.transpose f`). Then $f$ and $f^{\vee}$ have the same characteristic polynomial:

$$\operatorname{char}_A(f^{\vee}) = \operatorname{char}_A(f) \quad \text{in } A[X].$$

## Sources

- B. Conrad, *The Shimura construction in weight 2*, appendix to K. A. Ribet and W. A. Stein, *Lectures on Serre's conjectures*, §5.3, proof of Lemma 5.17, p. 71.
