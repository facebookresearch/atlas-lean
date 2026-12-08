# Single-parameter environments and VCG with reserves

A *single-parameter environment* has $n$ bidders and a nonempty family $\mathcal F \subseteq 2^{\{1, \dots, n\}}$ of *feasible* sets of bidders that can be served together. It is *downward-closed* if every subset of a feasible set is feasible, and a *matroid environment* if $\mathcal F$ is the family of independent sets of a matroid on the bidders (for example $k$ identical items, spanning trees of a graph, or matchable vertices of a bipartite graph). Bidder $i$ has a private valuation $v_i \ge 0$ for service.

A (deterministic) mechanism has an allocation rule $x : \mathbb{R}_{\ge 0}^n \to \{0, 1\}^n$ whose set of winners $\{i : x_i(v) = 1\}$ is feasible and a payment rule $p : \mathbb{R}_{\ge 0}^n \to \mathbb{R}_{\ge 0}^n$. It is *truthful* if $v_i x_i(v) - p_i(v) \ge v_i x_i(b_i, v_{-i}) - p_i(b_i, v_{-i})$ for all $i$, $v$ and $b_i \ge 0$, and *individually rational* if $p_i(v) \le v_i x_i(v)$. Its revenue is $\sum_i p_i(v)$.

The *VCG mechanism with reserve prices* $r = (r_1, \dots, r_n)$, written $\mathrm{VCG}_r$, deletes every bidder with $v_i < r_i$, chooses among the feasible sets of remaining bidders one maximizing the surplus $\sum_{i \in S} v_i$ (with a fixed tie-breaking rule), and charges each winner $i$ the least bid at which he would still win, its *threshold*; losers pay nothing. With $r = 0$ it is the VCG mechanism.

The valuations are independent, $v_i \sim F_i$. Write $h_i = f_i/(1 - F_i)$ for the hazard rate and $\varphi_i(v) = v - 1/h_i(v)$ for the [virtual valuation](../../optimal-auctions-and-virtual-valuations/virtual-value.md). $F_i$ is *regular* if $\varphi_i$ is nondecreasing on the support, and has a *monotone hazard rate* (MHR) if $h_i$ is nondecreasing there, which implies regularity. The *monopoly price* of $F_i$ is $r_i = \inf\{v \text{ in the support} : \varphi_i(v) \ge 0\}$; for regular $F_i$, $\varphi_i(v) \ge 0$ exactly when $v \ge r_i$. The *equal-revenue distribution* $F(z) = 1 - 1/z$ on $[1, \infty)$ is regular but not MHR.

## Depends on

- [Virtual valuation](../../optimal-auctions-and-virtual-valuations/virtual-value.md)

## Proof depends on

None.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 2 and Section 3.2 (matroid environments).
