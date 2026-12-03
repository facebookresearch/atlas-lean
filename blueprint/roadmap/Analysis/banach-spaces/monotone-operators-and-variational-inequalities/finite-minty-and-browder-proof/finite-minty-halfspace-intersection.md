# Every finite family of Minty halfspaces meets the convex set

Let K⊂E be convex and v1,...,vn∈D∩K, n≥1, for a monotone A:D→E*. There is u∈conv{v1,...,vn}⊂K with ⟨Av_j,u-v_j⟩≤0 for every j.

## Proof sketch

Form F from the preceding diagonal lemma and choose λ0 by the minimax lemma. Put u=sum_i λ0_i v_i. Choosing µ to be the jth unit probability vector gives F(λ0,µ)=⟨Av_j,u-v_j⟩≤0. Convexity places u in K. An empty finite family is handled by any point of a nonempty K.

## Depends on

- [Monotone maps into a dual space](../../../banach-spaces/monotone-operators-and-variational-inequalities/monotone-map.md)

## Proof depends on

- [The finite monotonicity form has a nonpositive simplex diagonal](finite-simplex-monotonicity-diagonal.md)
- [A nonpositive simplex diagonal gives a minimax strategy](bilinear-simplex-diagonal-minimax.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Problem31(A3)–(A5), printed pp.483–484.
