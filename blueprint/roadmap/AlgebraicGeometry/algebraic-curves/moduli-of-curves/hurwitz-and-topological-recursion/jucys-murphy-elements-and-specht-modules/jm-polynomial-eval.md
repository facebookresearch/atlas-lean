# Evaluation of polynomials at Jucys–Murphy elements

`jmPolynomialEval d p = ∑_{m ∈ p.support} p.coeff m •
  (jucysMurphy d 0)^{m 0} ⋯ (jucysMurphy d (d-1))^{m (d-1)}`.
Variable `k` is replaced by `jucysMurphy d k`, and the product of powers is taken in
increasing index order. When these elements commute, this is polynomial evaluation.
