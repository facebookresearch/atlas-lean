# Observation consistency

Let $\Sigma_{hi}$ be a set of high-level events and $\Sigma_o$
a set of observable events, let $Q$ be the projection onto $\Sigma_{hi}$, $P$ the projection
onto $\Sigma_o$, and $P_{hi}$ the projection onto $\Sigma_{hi} \cap \Sigma_o$. A language $L$ is
observation consistent when for all $t, t' \in Q(L)$ with $P_{hi}(t) = P_{hi}(t')$ there are
$s, s' \in L$ with $Q(s) = t$, $Q(s') = t'$ and $P(s) = P(s')$.
(Komenda and Masopust define this for prefix-closed languages $L$.)
