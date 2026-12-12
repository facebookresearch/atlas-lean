# Translation-commuting maps on compactly supported distributions

Let $L:\mathcal E'(\mathbb R^d)\to\mathcal D'(\mathbb R^d)$ be a continuous linear map, where $d\ge1$. Use the weak topologies of evaluation on smooth functions for the compactly supported inputs, and on compactly supported smooth tests for the outputs. For a vector $a$, write $(\tau_aT)(\varphi)=T(\varphi(\cdot+a))$. If $L(\tau_a T)=\tau_a(LT)$ for every $a$ and every input $T$, then there is a distribution $g$ such that

$$LT=g*T\qquad\text{for all }T\in\mathcal E'(\mathbb R^d).$$

The input has compact support; no compact support is required of the convolution kernel.

## Depends on

- [Compactly supported distributions and finite order](compactly-supported-distributions.md): compactly supported distributions act canonically on all smooth functions. These functions give the input evaluations used here.
- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md): an output distribution is tested on smooth compactly supported functions.

## Proof depends on

- [Tensor product of distributions](tensor-product-of-distributions.md): choose a smooth compactly supported cutoff $\chi(y)$ equal to one near $\operatorname{supp}T$. Then $\chi(y)\varphi(x+y)$ is a compactly supported smooth test on the product: $y$ and $x+y$ each lie in a fixed compact set on its support. The iterated pairing gives $(g*T)(\varphi)=T(y\mapsto g(\varphi(\cdot+y)))$; $T$ acts on the smooth inner function without requiring it to have compact support.
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md): use the topology of pointwise evaluations, here for the indicated dual pairs rather than a normed predual. A continuous linear scalar functional for this topology is a finite linear combination of its generating evaluations. Applied to $T\mapsto (LT)(\varphi)$, this lets translates of the point mass determine the answer on every input.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=348), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.2.4, Remark 11.2.4(a), p. 338, following Definition 11.2.6. The remark states the convolution conclusion for a linear map commuting with shifts, without specifying a continuity topology or giving a proof. The explicit weak-continuity hypothesis and verification here specify a sufficient precise version. For shifts see §11.1.3, Definition 11.1.6, (11.1.7), p. 333.
