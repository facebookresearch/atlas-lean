# Recovering a polynomial’s scalar Cauchy transform

Let (A,φ) be a C*-probability space, let x_i be self-adjoint, and let p=p* have a
self-adjoint linearization L_p of size N. With E=id_{M_N}⊗φ and Λ_ε(z)=diag(z,iε,…,iε),
G_{p(x)}(z) equals lim_{ε↓0}[E((Λ_ε(z)−L_p(x))^{−1})]_{11} for Im z>0.

## Proof sketch

The Schur resolvent comparison places Λ(z) in the matrix resolvent set. Openness and
continuity of inversion give the ε-limit. The expectation then extracts the scalar
Cauchy transform.

## Depends on

- [Existence of self-adjoint linearizations](polynomial-linearization-existence.md)
- [Matricial operator-valued Cauchy transforms](../../free-limits-and-transforms/operator-valued-cauchy-transform.md)
- [C-star probability spaces](cstar-probability-space.md)

## Proof depends on

- [The linearization resolvent comparison](linearization-schur-resolvent.md)

## Sources

- Serban Belinschi, Tobias Mai and Roland Speicher, Analytic subordination theory of operator-valued free additive convolution and the solution of a general random matrix problem, Journal für die reine und angewandte Mathematik 732 (2017), 21–53, DOI 10.1515/crelle- 2014-0138 — [checked edition](https://arxiv.org/abs/1303.3196), Corollary 3.6 and its proof, pp.19–20.
