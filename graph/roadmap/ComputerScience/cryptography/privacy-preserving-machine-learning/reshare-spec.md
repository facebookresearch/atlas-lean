# Multiplication of replicated sharings: the product and its fresh sharing

Let $R$ be a
commutative ring, let $x$ and $y$ be triples of shares and let
$z_i = x_iy_i + x_{i+1}y_i + x_iy_{i+1}$, indices modulo $3$.
* $z_0 + z_1 + z_2 = \sum_{j, j'} x_j y_{j'}$, a sum in which each of the nine products occurs
  once, and $z_0 + z_1 + z_2 = (x_0 + x_1 + x_2)(y_0 + y_1 + y_2)$.
* There is a map $g$ such that $z_i = g((x_i, x_{i+1}), (y_i, y_{i+1}))$ for all $x$, $y$ and
  every party $i$.
* For every triple $\alpha$ with $\alpha_0 + \alpha_1 + \alpha_2 = 0$, the reshared values
  $z_i + \alpha_i$ sum to $(x_0 + x_1 + x_2)(y_0 + y_1 + y_2)$.
* If $R$ is finite and $\alpha$ is drawn uniformly among the triples that sum to $0$, the triple
  $(z_i + \alpha_i)_i$ is uniform among the triples that sum to
  $(x_0 + x_1 + x_2)(y_0 + y_1 + y_2)$: it is distributed as a sharing of the product.

## Sources

- Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2 ($\Pi_{\mathrm{Mult}}$), p. 193, which states for shares modulo $m$ that the parties compute the local products locally, that these form a 3-out-of-3 sharing of the product and that resharing with a 3-out-of-3 sharing of zero gives a 2-out-of-3 sharing of it. Evans, Kolesnikov and Rosulek, *A Pragmatic Introduction to Secure Multi-Party Computation*, NOW Publishers (2018), §7.1.2, p. 129 in the authors' copy (version of June 11, 2022), state the sum of the nine products and the last point informally: "it suffices to compute all terms" $x_a \cdot y_b$, and the parties add "a random additive sharing of zero" to obtain "an independent sharing of xy".
