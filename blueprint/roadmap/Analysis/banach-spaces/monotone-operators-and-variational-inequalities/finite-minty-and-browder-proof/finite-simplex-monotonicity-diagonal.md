# The finite monotonicity form has a nonpositive simplex diagonal

Let E be real normed, A:D→E* monotone, and v1,...,vn∈D with n≥1. For F(λ,µ)=sum_(i,j)λ_iµ_j⟨Av_j,v_i-v_j⟩, one has F(λ,λ)≤0 for every probability vector λ∈Δ_n.

## Proof sketch

Interchange i and j in half of the sum to get F(λ,λ)=one-half sum_(i,j)λ_iλ_j⟨Av_j-Av_i,v_i-v_j⟩. Every pairing is nonpositive by monotonicity and every weight is nonnegative. This proves the required inequality on the simplex.

## Depends on

- [Monotone maps into a dual space](../../../banach-spaces/monotone-operators-and-variational-inequalities/monotone-map.md)
- [The probability simplex](../../../convex-analysis-and-variations/mirror-descent/simplex.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Problem31(A3) and its partial solution, printed pp.483 and555.
