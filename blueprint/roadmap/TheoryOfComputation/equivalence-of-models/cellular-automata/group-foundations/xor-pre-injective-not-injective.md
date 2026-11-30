# The XOR cellular automaton is pre-injective but not injective

Let $A = \mathbb{Z}/2\mathbb{Z}$ and let $\tau \colon A^{\mathbb{Z}} \to A^{\mathbb{Z}}$ be
$\tau(x)(n) = x(n) + x(n + 1)$, the [cellular automaton](cellular-automata-on-groups.md) over $\mathbb{Z}$ with
memory set $\{0, 1\}$ and local map $\mu(p) = p(0) + p(1)$ (elementary rule $102$). Then $\tau$ is
[pre-injective](pre-injectivity.md) but not injective: the two constant configurations both map to the
constant configuration $0$. Moreover every configuration has exactly two preimages, so $\tau$ is surjective.

**Proof sketch.** Suppose $\tau(x) = \tau(x')$ and $x(n_0) = x'(n_0)$ for some $n_0$. Then
$x(n_0 + 1) = \tau(x)(n_0) - x(n_0) = x'(n_0 + 1)$ and $x(n_0 - 1) = \tau(x)(n_0 - 1) - x(n_0) = x'(n_0 - 1)$, and
by induction $x = x'$. Almost equal configurations agree somewhere, as $\mathbb{Z}$ is infinite, so there is no
diamond. Given $y$, each choice of $x(0) \in A$ extends uniquely, by $x(n + 1) = y(n) - x(n)$ and
$x(n - 1) = y(n - 1) - x(n)$, to a solution of $\tau(x) = y$, which gives the two preimages.

## Depends on

- [Pre-injective cellular automata over a group](pre-injectivity.md)

## Proof depends on

None beyond the definitions listed above; the argument is given on this page.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.1, Example 3.2 and Remark 3.4 (rule $102$), and §3.5, Example 3.15 (pre-injective, not injective). The count of preimages is the direct computation above.
