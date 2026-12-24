# Unitary lifts in a tracial ultraproduct

Let $\mathcal U$ be a nonprincipal ultrafilter on $\mathbb N$ and let $(N_n,\tau_n)$ be tracial von Neumann algebras. Write $[x]_{\mathcal U}$ for the class of an operator-norm-bounded sequence $x=(x_n)$, $x_n\in N_n$, in the [tracial ultraproduct](tracial-ultraproduct-conventions.md) $P=\prod_{n\to\mathcal U}N_n$. The trace used on $P$ is

$$
\tau_{\mathcal U}([x]_{\mathcal U})=\lim_{n\to\mathcal U}\tau_n(x_n).
$$

For a unitary $u=[x]_{\mathcal U}\in P$, a **unitary lift** of $u$ is a sequence $s=(s_n)$ with $s_n\in N_n$ and $s_n^*s_n=s_ns_n^*=1$ for every $n$, such that $[s]_{\mathcal U}=u$. The representative condition in this quotient is

$$
\lim_{n\to\mathcal U}\tau_n\bigl((s_n-x_n)^*(s_n-x_n)\bigr)=0.
$$

Write $\mathcal L(u)$ for the set of these lifts. For a constant family $(N,\tau)$ the quotient is $N^{\mathcal U}$ and every coordinate of a lift belongs to $N$.

## Depends on

- [Ultrafilters](../../../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)
- [Tracial-ultraproduct conventions](tracial-ultraproduct-conventions.md)

## Proof depends on

None.

## Sources

- S. Popa, *Independence properties in subalgebras of ultraproduct II$_1$ factors*, Journal of Functional Analysis **266** (2014), 5818–5846. Version read: [arXiv:1308.3982v3](https://arxiv.org/abs/1308.3982v3), §§1.1 and 1.6 (traces, quotient ideal, ultraproduct trace and constant family).
- S. Kunnawalkam Elayavalli and G. Patchell, *Sequential commutation in tracial von Neumann algebras*, Journal of Functional Analysis **288** (2025), 110719. Version read: [arXiv:2311.06392v4](https://arxiv.org/abs/2311.06392v4), §2.1 and Lemma 3.2(2), for the unitary representative convention in an ultrapower.
