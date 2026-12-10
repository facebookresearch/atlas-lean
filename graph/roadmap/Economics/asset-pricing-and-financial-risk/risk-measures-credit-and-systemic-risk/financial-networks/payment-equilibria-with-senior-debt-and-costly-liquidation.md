# Payment equilibria with senior debt and costly liquidation

Consider $n$ risk-neutral banks over three dates $t = 0, 1, 2$. Bank $i$ invests in a project paying a random amount $z_i$ at $t = 1$ and, if held to maturity, a fixed non-pledgeable amount $A$ at $t = 2$; the project can be liquidated early at $t = 1$, recovering a fraction $\zeta$ of the liquidated value, where $0 < \zeta < 1$. Each bank owes a senior outside obligation $v > 0$ at $t = 1$. Bank $j$ owes bank $i$ the face value $y_{ij} \ge 0$ (junior, equal priority among banks); write $y_j = \sum_{i \ne j} y_{ij}$. The *financial network* is the collection $\{y_{ij}\}$. Given repayments $x_{js} \in [0, y_{js}]$, bank $j$ has funds $h_j = c_j + z_j + \sum_{s \ne j} x_{js}$, liquidates $\ell_j = [\min\{ (v + y_j - h_j)/\zeta, A \}]^+$, and pays creditor $i$ the amount $x_{ij} = (y_{ij} / y_j) [\min\{ y_j, h_j + \zeta \ell_j - v \}]^+$. A *payment equilibrium* is a collection of repayments and liquidations satisfying these equations for all banks simultaneously; it generalizes the [Eisenberg–Noe clearing vector](eisenberg-noe-clearing-vectors.md) by adding senior claims and costly liquidation.

**Theorem.** For every financial network, cash holdings $c_j \ge 0$ and realization of returns, a payment equilibrium exists.

## Depends on

- [Eisenberg–Noe clearing vectors](eisenberg-noe-clearing-vectors.md): clearing vectors, which payment equilibria generalize.

## Proof depends on

- [Brouwer's fixed-point theorem for products of simplices](../../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-pi.md): applied to the continuous self-map of the box $\prod_j [0, y_j]$ in Appendix B (Lemma B2 and proof of Proposition 1).

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, “Systemic risk and stability in financial networks”, *American Economic Review* 105(2) (2015), 564–608, <https://doi.org/10.1257/aer.20130456>; published version hosted by the first author's department: <https://economics.mit.edu/sites/default/files/publications/Systemic%20Risk%20and%20Stability%20in%20Financial%20Networks..pdf>: Section I (the model and the network), Section II (equations (1) and (2), Definition 2 and the existence part of Proposition 1) and Appendix B (Lemma B2 and the existence part of the proof of Proposition 1).
