# Portfolio compression and systemic risk

Consider [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): a liabilities matrix $X$ with zero diagonal, a conservative compression network cycle $\mathcal{C}$ with maximal capacity $\mu_{\max}$ and $0 < \mu \le \mu_{\max}$, payment obligations $L = VX$, initial margins $JX$, liquidity buffers $b$ and $\gamma \in [0, 1]$, a valuation function $\mathbb{V}$ with parameter $k$, and the greatest re-evaluated equities $E^*$ and $E^{\mathcal{C}, \mu; \gamma; *}$ of the systems before and after compression, which exist by the Knaster–Tarski theorem (see Expansion). A node is in *fundamental default* if it defaults even when all other nodes pay in full.

**Theorem.**

1. Nodes not reachable by a directed path of positive obligations from the cycle have the same greatest re-evaluated equity with and without compression.
2. Every node in fundamental default after compression (in default even if all others pay in full) is in fundamental default before it.
3. If compression along $\mathcal{C}$ is harmful, then (a) some node of the cycle is in default before compression; (b) some node of the cycle is in default after compression and repays a strictly smaller proportion of its obligations, $\mathbb{V}((E^{\mathcal{C},\mu;\gamma;*}_i + \bar L^{\mathcal{C},\mu}_i)/\bar L^{\mathcal{C},\mu}_i) < \mathbb{V}((E^*_i + \bar L_i)/\bar L_i)$; and (c) $\mathbb{V}$ is not a zero-recovery valuation $\mathbb{V}(y) = \mathbf{1}_{\{y \ge 1 + k\}} + \tilde J \mathbf{1}_{\{y < 1 + k\}}$ with $\tilde J \in [0, 1]$.
4. In particular, if no node of the cycle defaults before compression, or every node of the cycle repays at least as large a proportion after compression, or the valuation function is constant or of zero-recovery type, then $E^* \le E^{\mathcal{C},\mu;\gamma;*}$ componentwise and compression reduces systemic risk.

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): compression cycles, payment systems, re-evaluated equity and default.
- [Eisenberg–Noe clearing vectors](eisenberg-noe-clearing-vectors.md): the clearing model that the re-evaluated equity extends.

## Proof depends on

- The proof uses the prerequisites listed under Expansion.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- The Knaster–Tarski fixed-point theorem, from the Knaster–Tarski fixed-point theorem card under Order (fixed points and domain theory), whose pages state that the least fixed point $\operatorname{lfp} f$ and the greatest fixed point $\operatorname{gfp} f$ of a monotone self-map $f$ of a complete lattice are the least and the greatest fixed points, and that $f \mapsto \operatorname{lfp} f$ and $f \mapsto \operatorname{gfp} f$ are monotone; applied to $\Phi$ on the order interval $[b - \bar L, b + \bar A - \bar L]$ to give the greatest re-evaluated equities, and, through the monotonicity of $f \mapsto \operatorname{gfp} f$, to compare them when $\Phi \le \Phi'$ pointwise (parts 1, 2 and 4).
- The reachability argument of part 1: equities of nodes not reachable from the cycle depend only on the restriction of the system to them.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 2 (Definition 2.1), Section 3 (Definitions 3.1–3.6 with the existence remark after (15), Remark 3.7, Assumption 3.9, Definitions 3.10 and 3.11), Section 4 (Proposition 4.2, Definitions 4.3–4.4, Proposition 4.6, Theorem 4.7, Propositions 4.8, 4.9 and 4.12, Corollary 4.10).
