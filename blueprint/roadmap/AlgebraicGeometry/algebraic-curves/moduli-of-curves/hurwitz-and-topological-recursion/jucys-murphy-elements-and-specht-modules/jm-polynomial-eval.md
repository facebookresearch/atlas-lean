# Evaluation of polynomials at Jucys–Murphy elements

`jmPolynomialEval d p` is $\sum_{m} c_m \, J_0^{m(0)} \cdots J_{d-1}^{m(d-1)}$, where $m$ runs
over `p.support`, $c_m$ is `p.coeff m` and $J_k$ is `jucysMurphy d k`.
Variable `k` is replaced by `jucysMurphy d k`, and the product of powers is taken in
increasing index order. When these elements commute, this is polynomial evaluation.
