# O(k)-time membership test for Mykkeltveit's set

This page asks how to decide, for a single $k$-mer, whether it belongs to Mykkeltveit's set $D_k$ without building or storing the set. It also asks how much time and memory such a test needs.

**Setting.** Let $\Sigma = \{0, 1, \dots, \sigma - 1\}$ (for DNA, $A = 0, C = 1, G = 2, T = 3$) and let $x = x_0 x_1 \cdots x_{k-1}$ be a $k$-mer over $\Sigma$. Its one-letter rotation is $x' = x_{k-1} x_0 \cdots x_{k-2}$. A *pure cycle* is the set of cyclic rotations of a $k$-mer. The imaginary part of the Mykkeltveit embedding of $x$ is

$$I(x) = \sum_{i=0}^{k-1} x_i \sin\tfrac{2\pi i}{k},$$

and $x$ is *positive* if $I(x) > 0$. Within each pure cycle the positive rotations are consecutive, and either all rotations have $I = 0$ or the positive and negative blocks are separated by at most one zero rotation on each side. Rotations are compared lexicographically as digit strings over $0 < 1 < \dots < \sigma - 1$. The *doubled string* of $x$ is $xx = x_0 \cdots x_{k-1} x_0 \cdots x_{k-1}$, whose windows of length $k$ are the rotations of $x$.

**Mykkeltveit's set.** $D_k$ contains, from each pure cycle, the first positive rotation in counterclockwise order, that is, the positive $x$ whose rotation $x'$ has $I(x') \le 0$; from a pure cycle with all $I = 0$ it contains one representative (the lexicographically smallest rotation).

**Proposition.** Membership $x \in D_k$ can be decided in $O(k)$ time and $O(1)$ extra memory: compute $I(x)$ and $I(x')$; return true if $I(x) > 0 \ge I(x')$; if $I(x) = I(x') = 0$, all rotations have zero embedding and $x$ is accepted iff it is the lexicographically smallest rotation, which a single $O(k)$ scan over the doubled string decides.

## Depends on

- [Mykkeltveit's set is a minimum decycling set](mykkeltveit-s-set-is-a-minimum-decycling-set.md)
- [Rotation orbit of a tuple](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/tuple-rotation-orbit.md)

## Proof depends on

None.

## Expansion

The membership test avoids storing $D_k$, whose size grows like $\sigma^k/k$, which is what allows decycling-based minimizer orders for $k$ in the hundreds.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, "Efficient minimizer orders for large values of k using minimum decycling sets", *Genome Research* (2023), Proposition 1 (Algorithm 1 correctness) in Methods, *Decycling-set-based minimizer orders*, building on Mykkeltveit (1972), Lemma 1. <https://doi.org/10.1101/gr.277644.123> (PMC10538483)
