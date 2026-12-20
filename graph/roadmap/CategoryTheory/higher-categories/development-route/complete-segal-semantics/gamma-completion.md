# Completion preserves special Γ diagrams

Let $n\ge1$ and let $A$ be a covariant diagram on finite pointed sets with values in $n$-fold Segal spaces, not assumed complete. Write $A_m$ for its value on $\{0,\ldots,m\}$ pointed at $0$. Suppose that for each $m\ge0$ the $m$ single-label projections induce a levelwise weak equivalence $A_m\to A_1^m$ of $n$-fold Segal spaces, with the empty product a point.

Apply the $n$-fold completion functor to each value and each structure map. The resulting diagram is a symmetric monoidal complete $n$-fold Segal space: for every $m$ its comparison

$$
\widehat{A_m}\longrightarrow (\widehat{A_1})^m
$$

is a levelwise weak equivalence. The comparison uses the completed projections, with the finite-product comparison for completion taken up to weak equivalence. The completion maps $A_m\to\widehat{A_m}$ are weak equivalences in the complete Segal localization; this does not require them to be levelwise equivalences before completion.

## Depends on

- [All-arity operations of a special Γ diagram](gamma-operation-spans.md)
- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)

## Proof depends on

- [Dwyer–Kan recognition for higher Segal models](higher-dwyer-kan-recognition.md)

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), *Algebraic & Geometric Topology* 19 (2019), 533–655, §2.3.1, Definition 2.12, Remark 2.13 and Definition 2.14 (pp. 556–557), Definition 3.3, Remarks 3.4–3.5 and Lemma 3.7 with its preceding product comparison (pp. 567–568).
