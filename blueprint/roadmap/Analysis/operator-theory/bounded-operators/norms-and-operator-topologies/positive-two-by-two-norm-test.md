# The positive two-by-two operator norm test

For a bounded operator T:H→K between complex Hilbert spaces and t≥0, the block operator
[[t I_K,T],[T*,t I_H]] on K⊕H is positive if and only if ||T||≤t.

## Proof sketch

The norm bound makes its quadratic form nonnegative by Cauchy–Schwarz. Conversely
positivity evaluated on scalar multiples of two vectors gives |⟨y,Tx⟩|≤t||x||||y||; take
the supremum over unit vectors. The t=0 and zero-space cases follow from the same
quadratic form.

## Depends on

- [Bounded linear operators between normed spaces](bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../hilbert-adjoint-operator.md)
- [Positive operator on a real or complex inner product space](../positive-operator-hilbert.md)

## Sources

- Ali S. Kavruk, Vern I. Paulsen, Ivan G. Todorov and Mark Tomforde, Tensor products of operator systems, Journal of Functional Analysis 261 (2011), 267–299, DOI 10.1016/j.jfa.2011.03.014; arXiv:0910.2210 0910.2210v3 fixed author version — [checked edition](https://arxiv.org/pdf/0910.2210v3), §3 Paulsen-system positivity and Proposition 3.6.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.6.9.8, matrix positivity norm estimates.
