# The linearization resolvent comparison

Evaluate a linearization L_p at x₁,…,x_n in a unital complex algebra A and put
P=p(x₁,…,x_n). For Λ(z)=diag(z,0,…,0), z−P is invertible if and only if Λ(z)−L_P is
invertible, and the 11-entry of the latter inverse is (z−P)^{−1}.

## Proof sketch

Factor the block matrix using its invertible lower-right corner −Q. Its Schur complement
is z+uQ^{−1}v=z−P, and the explicit block inverse gives the 11-entry.

## Depends on

- [Self-adjoint polynomial linearizations](self-adjoint-polynomial-linearization.md)

## Sources

- Serban Belinschi, Tobias Mai and Roland Speicher, Analytic subordination theory of operator-valued free additive convolution and the solution of a general random matrix problem, Journal für die reine und angewandte Mathematik 732 (2017), 21–53, DOI 10.1515/crelle- 2014-0138 — [checked edition](https://arxiv.org/abs/1303.3196), Proposition 3.2 and Corollary 3.3, pp.17–18.
