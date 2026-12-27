# Coordinatewise independent lifts

Fix a II$_1$ factor $(N,\tau)$, a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$ and unitaries $u,v\in N^{\mathcal U}$. For an integer $k\ge 1$, say that $u,v$ **admit coordinatewise $k$-independent lifts** if

$$
\exists s\in\mathcal L(u)\ \exists t\in\mathcal L(v)\quad
\forall n\in\mathbb N,\quad I_k^N(s_n,t_n).
$$

Here $\mathcal L$ denotes [unitary lifts](unitary-lifts.md). At each index $n$, the [independence test](independence-of-unitaries.md) uses the trace of $N$ and all centered alternating words of length $k$ for $W^*(s_n),W^*(t_n)$. It never pairs $s_n$ with $t_m$ for $m\ne n$.

**Problem 30.** For each input pair satisfying $I_2^{N^{\mathcal U}}(u,v)$ in the ultrapower trace, the requested condition is the one above with $k=2$.

**Problem 31.** For each freely independent input pair, distinguish two readings of the requested condition:

- Lifts may depend on the length:

    $$
    \forall k\ge 1\ \exists s\in\mathcal L(u)\ \exists t\in\mathcal L(v)\quad
    \forall n\in\mathbb N,\quad I_k^N(s_n,t_n).
    $$

- One pair of lifts must work at every length:

    $$
    \exists s\in\mathcal L(u)\ \exists t\in\mathcal L(v)\quad
    \forall k\ge 1\ \forall n\in\mathbb N,\quad I_k^N(s_n,t_n).
    $$

In either formula, the variant testing only a $\mathcal U$-large set of indices at each length replaces the innermost universal condition by

$$
\{n\in\mathbb N:I_k^N(s_n,t_n)\}\in\mathcal U.
$$

That set may depend on $k$. Requiring one large set for all lengths with fixed lifts would instead put $\exists E\in\mathcal U$ before $\forall k\ge 1$ and test every $n\in E$. These are reading conventions, not a choice of quantifier order attributed to the survey.

## Depends on

- [Tracial-ultraproduct conventions](tracial-ultraproduct-conventions.md)
- [Independence of unitaries](independence-of-unitaries.md)
- [Unitary lifts in a tracial ultraproduct](unitary-lifts.md)

## Proof depends on

None.

## Sources

- S. Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors](https://arxiv.org/abs/2511.20377v3), arXiv:2511.20377v3 (2026), p. 1, opening conventions, and p. 4, “Lifting problems”, introductory paragraph and Problems 30–31.
- S. Kunnawalkam Elayavalli and G. Patchell, *Sequential commutation in tracial von Neumann algebras*, Journal of Functional Analysis **288** (2025), 110719. Version read: [arXiv:2311.06392v4](https://arxiv.org/abs/2311.06392v4), §2.5, Theorem 2.17, for the common-index convention in its Haar-unitary setting only.
