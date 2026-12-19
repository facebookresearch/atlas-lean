# DBSP: incremental view maintenance as stream calculus

Let $A$ be an abelian group and consider streams $s : \mathbb{N} \to A$. Integration $I$ (running sum) and
differentiation $D$, with $D(s)[t] = s[t] - s[t-1]$ and $s[-1] = 0$, are mutually inverse causal linear
time-invariant operators; $z^{-1}$ denotes the delay by one step, an operator is linear time-invariant when it is
additive and commutes with $z^{-1}$, and causal when its output at time $t$ depends only on its input up to time $t$.
For a stream operator $Q$ define its incremental version $Q^\Delta = D \circ Q \circ I$. Then:

1. (chain rule) $(Q_1 \circ Q_2)^\Delta = Q_1^\Delta \circ Q_2^\Delta$;
2. every linear time-invariant operator $Q$ satisfies $Q^\Delta = Q$;
3. for a bilinear time-invariant operator $\times$ (additive in each argument, with
   $z^{-1}(a \times b) = z^{-1}(a) \times z^{-1}(b)$) and streams of changes $a, b$, the incremental version
   $(a \times b)^\Delta = D(I(a) \times I(b))$ satisfies

    $$(a \times b)^\Delta = a \times b + z^{-1}(I(a)) \times b + a \times z^{-1}(I(b)).$$

## Sources

- M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental view maintenance for rich query languages*, VLDB 2023, arXiv:2203.16684, Proposition 3.2, Theorem 3.3 and Theorem 3.4. <https://arxiv.org/pdf/2203.16684>
