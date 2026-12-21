# Restriction leaf counts bound the weighted Fourier norm

Let $f$ be a real-valued function on $n$ Boolean coordinates. A uniform seed in a finite
set chooses the live coordinates $J$; independently fix every other coordinate to a
uniform bit. Suppose each resulting function is a sum of $L$ weighted subcube indicators.
A subcube specifies a pattern on some coordinates, and each real weight has magnitude at
most one. Then the sum over parity sets $S$ of $|\widehat f(S)|\Pr[S\subseteq J]$ is at
most the expected $L$, where a Fourier coefficient is uniform parity correlation. This
applies to the leaves of restricted sign-valued decision trees, even when $L$ varies with
the restriction. If every parity set of size at most $k$ survives with probability at least
$a$, then $a$ times the Fourier norm on these levels obeys the same bound. With independent
retention at rate $\delta$, the survival weights are $\delta^{|S|}$. For an empty seed set
all seed averages and weights are taken as zero.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Lemma 4.23, p. 102, bounds the weighted Fourier one-norm of a sign function under independent random restrictions by an expected decision-tree-depth quantity. Theorem 4.24 uses it for bounded-width DNFs. The finite term-count bound for real labels and the supplied live-set law is proved here.
