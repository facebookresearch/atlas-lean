# Myerson's lemma for single-parameter environments with general supports

In a [single-parameter environment](single-parameter-environments-and-vcg-with-reserves.md), let the valuations be independent with $v_i \sim F_i$, where each $F_i$ has a density that is continuous and positive on an interval of $[0, \infty)$, possibly unbounded, and a finite mean, assumed here, and let $(x, p)$ be a truthful mechanism with measurable allocation and payment rules and integrable payments, assumed here. Then for every bidder $i$, with $a_i$ the lowest point of the support of $F_i$, $\mathbb{E}[p_i(v)] = \mathbb{E}[\varphi_i(v_i)\,x_i(v)]$ $- \mathbb{E}[a_i\,x_i(a_i, v_{-i}) - p_i(a_i, v_{-i})]$, with $\varphi_i(v_i)\,x_i(v)$ integrable; the consequences of the [bounded-support version](myersons-lemma-for-single-parameter-environments.md) follow.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [Myerson's lemma for single-parameter environments](myersons-lemma-for-single-parameter-environments.md)

## Expansion

The missing provider is Myerson's revenue identity for one agent whose value has a positive continuous density on an unbounded interval with a finite mean; the existing provider is stated on a closed bounded interval. With it, the Fubini argument of the bounded-support version applies. A good expansion proves the identity by truncation and monotone convergence, using $v(1 - F(v)) \to 0$, which follows from the finite mean.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 2, Proposition 2.1, for supports that are arbitrary intervals of the nonnegative reals.
