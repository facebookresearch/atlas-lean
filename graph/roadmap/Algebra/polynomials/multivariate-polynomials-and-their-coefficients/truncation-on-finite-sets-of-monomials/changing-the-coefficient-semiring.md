# Truncation commutes with changing coefficients

Let $\varphi:R\to R'$ be a unital homomorphism of commutative semirings. Let $f$ be a formal series over $R$ in a set $I$ of variables and let $S$ be a finite set of monomial exponents. Write $T_S^R$ and $T_S^{R'}$ for truncation to $S$ over the indicated coefficient semirings. Then

$$T_S^{R'}\bigl(\varphi_{\rm series}(f)\bigr)=\varphi_{\rm poly}\bigl(T_S^R(f)\bigr).$$

On the left the coefficients of the whole series are mapped first; on the right only the resulting polynomial is mapped. No injectivity of $\varphi$ is assumed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.truncFinset_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Trunc.lean#L120 "MvPowerSeries.truncFinset_map").
