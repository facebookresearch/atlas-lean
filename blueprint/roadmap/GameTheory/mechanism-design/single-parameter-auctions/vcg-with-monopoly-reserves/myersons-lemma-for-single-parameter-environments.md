# Myerson's lemma for single-parameter environments

In a [single-parameter environment](single-parameter-environments-and-vcg-with-reserves.md), let the valuations be independent with $v_i \sim F_i$, where each $F_i$ has a density that is continuous and positive on a bounded interval $[a_i, b_i] \subseteq [0, \infty)$, $a_i < b_i$, and let $(x, p)$ be a truthful mechanism whose allocation and payment rules are measurable and whose payments are integrable, assumed here. Then for every bidder $i$

$$\mathbb{E}[p_i(v)] = \mathbb{E}[\varphi_i(v_i)\,x_i(v)] - \mathbb{E}\big[a_i\,x_i(a_i, v_{-i}) - p_i(a_i, v_{-i})\big].$$

So if $(x, p)$ is individually rational, $\mathbb{E}[p_i(v)] \le \mathbb{E}[\varphi_i(v_i)\,x_i(v)]$, with equality when every winner pays at least the lowest value $a_i$ of its distribution, since then the lowest type's utility is zero.

## Proof sketch

Fix $v_{-i}$. Truthfulness makes $(x_i(\cdot, v_{-i}), p_i(\cdot, v_{-i}))$ a single-agent mechanism that is incentive compatible on $[a_i, b_i]$, so Myerson's revenue identity gives

$$
\int p_i f_i = \int \varphi_i x_i f_i - (a_i x_i(a_i, v_{-i}) - p_i(a_i, v_{-i}))
$$

. Integrate over $v_{-i}$ (Fubini). With individual rationality the lowest type's utility is nonnegative. If the lowest type wins and pays at least $a_i$, individual rationality forces payment $a_i$; if it loses, its payment is nonnegative and at most $0$; either way its utility is $0$.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [Myerson's revenue identity (4.10)](../../optimal-auctions-and-virtual-valuations/integral-payment-mul-density.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 2, Proposition 2.1 (attributed to Myerson 1981).
