# Payment equilibria with senior debt and costly liquidation

Consider $n$ risk-neutral banks over three dates $t = 0, 1, 2$. Bank $i$ invests in a project paying a random amount $z_i$ at $t = 1$ and, if held to maturity, a fixed non-pledgeable amount $A$ at $t = 2$; the project can be liquidated early at $t = 1$, recovering a fraction $\zeta$ of the liquidated value, where $0 < \zeta < 1$. Each bank owes a senior outside obligation $v > 0$ at $t = 1$. Bank $j$ owes bank $i$ the face value $y_{ij} \ge 0$ (junior, equal priority among banks); write $y_j = \sum_{i \ne j} y_{ij}$. The *financial network* is the collection $\{y_{ij}\}$. Given repayments $x_{js} \in [0, y_{js}]$, bank $j$ has funds $h_j = c_j + z_j + \sum_{s \ne j} x_{js}$, liquidates $\ell_j = [\min\{ (v + y_j - h_j)/\zeta, A \}]^+$, and pays creditor $i$ the amount $x_{ij} = (y_{ij} / y_j) [\min\{ y_j, h_j + \zeta \ell_j - v \}]^+$. A *payment equilibrium* is a collection of repayments and liquidations satisfying these equations for all banks simultaneously; it generalizes the [Eisenberg–Noe clearing vector](eisenberg-noe-clearing-vectors.md) by adding senior claims and costly liquidation.

**Theorem.** For every financial network, cash holdings $c_j \ge 0$ and realization of returns, a payment equilibrium exists.

Write $q_{ij} = y_{ij}/y_j$ (and $q_{ij} = 0$ if $y_j = 0$), $Q = (q_{ij})$, and $e_j = c_j + z_j - v$. A vector $x \in \mathbb{R}^n$ of total repayments gives a payment equilibrium, with $x_{ij} = q_{ij} x_j$ and $\ell = \zeta^{-1} [\min\{ y - (Qx + e), \zeta A \mathbf{1} \}]^+$ componentwise, exactly when $x = [\min\{ Qx + e + \zeta A \mathbf{1}, y \}]^+$ componentwise; this follows by simplifying the two defining equations. The map $x \mapsto [\min\{ Qx + e + \zeta A \mathbf{1}, y \}]^+$ is continuous and sends the box $\prod_j [0, y_j]$ into itself. The box is affinely homeomorphic to a product of simplices: a factor $[0, y_j]$ with $y_j > 0$ is the image of the one-dimensional simplex $\{ (s, 1 - s) : 0 \le s \le 1 \}$ under $(s, 1 - s) \mapsto s y_j$, and a factor with $y_j = 0$ is a point, the simplex on one vertex. Conjugating the map by this homeomorphism gives a continuous self-map of the product of simplices, whose fixed point corresponds to a fixed point of the original map.

## Depends on

- [Eisenberg–Noe clearing vectors](eisenberg-noe-clearing-vectors.md): clearing vectors, which payment equilibria generalize.

## Proof depends on

- [Brouwer's fixed-point theorem for products of simplices](../../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-pi.md): a continuous self-map of a finite product of simplices has a fixed point, applied after the affine homeomorphism given on the page.
- The reduction of the two defining equations to the single fixed-point equation is the algebra of Lemma B2 of the source, and the affine homeomorphism of the box with a product of simplices is given on the page.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, “Systemic risk and stability in financial networks”, *American Economic Review* 105(2) (2015), 564–608, <https://doi.org/10.1257/aer.20130456>; published version hosted by the first author's department: <https://economics.mit.edu/sites/default/files/publications/Systemic%20Risk%20and%20Stability%20in%20Financial%20Networks..pdf>: Section I (the model and the network), Section II (equations (1) and (2), Definition 2 and the existence part of Proposition 1) and Appendix B (Lemma B2 and the existence part of the proof of Proposition 1).
