# Chen-Doty-Soloveichik theorem: deterministic chemical reaction networks compute exactly the semilinear functions

A function on molecular counts is computed deterministically by a chemical reaction network, in the sense that the output count stabilizes to the right value along every fair path, exactly when its graph is a semilinear set.

Let a chemical reaction network have finite species set $\Lambda$, input species $X_1,\dots,X_k$, output species $Y_1,\dots,Y_l$ and an initial leader species $L$, with reactions acting on configurations $c\in\mathbb N^\Lambda$. For $x\in\mathbb N^k$ let $c_x$ contain $x_i$ copies of $X_i$, one $L$ and nothing else. A configuration $c$ is output stable if every configuration reachable from $c$ has the same output counts. The network stably computes $f:\mathbb N^k\to\mathbb N^l$ if for every $x$ and every configuration $c$ reachable from $c_x$ there is an output-stable configuration reachable from $c$ whose output counts equal $f(x)$.

**Theorem (Chen, Doty and Soloveichik, 2014).** Under the hypotheses above, a function $f$ is stably computable by a chemical reaction network with a leader if and only if its graph is semilinear:

$$
f\ \text{stably computable}\iff\{(x,y)\in\mathbb N^{k}\times\mathbb N^{l}:\ y=f(x)\}\ \text{is semilinear}.
$$

Equivalently, $f$ is piecewise affine with rational coefficients on finitely many periodic regions. The leader can be removed when $f(0)=0$, by the theorem of Doty and Hajiaghayi.

## Depends on

None.

## Proof depends on

- [Angluin-Aspnes-Eisenstat-Ruppert theorem: stably computable predicates of population protocols are semilinear](angluin-aspnes-eisenstat-ruppert-population-protocols-semilinear.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stable computation of functions by reaction networks and output-stable configurations.
2. Structure of semilinear functions as eventually affine maps on finitely many periodic cones.
3. Construction: parallel networks for each affine piece and a predicate network selecting the correct piece.
4. Converse via the semilinearity of stably decidable predicates applied to the graph of $f$.

## Sources

- [H.-L. Chen, D. Doty and D. Soloveichik, *Deterministic function computation with chemical reaction networks*, Natural Computing 13(4) (2014), 517-534.](https://doi.org/10.1007/s11047-013-9393-6)
