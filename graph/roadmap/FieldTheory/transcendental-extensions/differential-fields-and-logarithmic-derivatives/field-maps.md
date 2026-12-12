# Logarithmic differentiation commutes with a differential field embedding

Let $i:F\to K$ be a field embedding and let $D_F,D_K$ be derivations on the respective fields with $D_K(i(x))=i(D_F(x))$ for all $x\in F$. Then for each $a\in F$,

$$\ell_{D_K}(i(a))=i\bigl(\ell_{D_F}(a)\bigr).$$

Each $\ell_D(x)$ denotes $D(x)/x$ with total division, so $a=0$ is allowed. No finiteness assumption on $K/F$ is used.

## Sources

- R. C. Churchill, [*Liouville’s Theorem on Integration in Terms of Elementary Functions*](https://ksda.ccny.cuny.edu/PostedPapers/liouv06.pdf), corrected and extended September 2006 version, §1, (1.3), p. 2, for a morphism commuting with derivations, and §4, p. 18, for the quotient defining the logarithmic derivative. The full comparison, including zero, is the pinned assertion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Differential.logDeriv_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Differential/Basic.lean#L82 "Differential.logDeriv_algebraMap").
