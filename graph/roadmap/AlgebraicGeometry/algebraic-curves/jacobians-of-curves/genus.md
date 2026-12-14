# Genus of a smooth proper curve

Let $k$ be a field and let $C$ be a proper, geometrically irreducible $k$-scheme that is smooth
of relative dimension $1$. Its genus is the nonnegative integer

$$
g(C) = \dim_k H^1(C, \mathcal O_C),
$$

where $H^1(C, \mathcal O_C)$ is the first cohomology group of the structure sheaf. No
choice of a $k$-rational point is needed.

## Sources

- The Stacks Project, [Definition 53.8.1 (Tag 0BY7)](https://stacks.math.columbia.edu/tag/0BY7), for the cohomological definition, and [Lemma 33.26.2 (Tag 04L2)](https://stacks.math.columbia.edu/tag/04L2), for constant global functions on a proper geometrically integral variety. Smoothness and geometric irreducibility give geometric integrality here.
- Christian Merten, algebraic-geometry version of the *Jacobian challenge*, Lean Zulip, #Autoformalization > Jacobian challenge, https://leanprover.zulipchat.com/#narrow/stream/583336-Autoformalization/topic/Jacobian%20challenge/near/587802685. Problem `jacobian_challenge_alggeo` of the lean-eval benchmark.
