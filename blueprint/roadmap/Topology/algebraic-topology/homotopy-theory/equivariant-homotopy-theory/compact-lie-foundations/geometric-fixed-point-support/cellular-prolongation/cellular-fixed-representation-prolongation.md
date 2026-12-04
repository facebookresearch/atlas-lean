# Fixed-representation prolongation on closed free presentations

For $Y\in\mathcal C_{\mathcal E}$ with a chosen sequential closed free presentation, construct a quotient orthogonal spectrum $P_{\mathrm{cell}}Y$ by replacing each $F_V^{\mathcal E}A$ by $F_{V^N}^JA$ and taking the corresponding closed pushouts and sequential union. This comes with a natural diagram map $\eta_Y:Y\to U_\phi P_{\mathrm{cell}}Y$.

## Construction

At the initial wedge use the free prolongation and its unit. Inductively, an attaching map $F_V^{\mathcal E}A\to Y_m$ corresponds to $A\to Y_m(V)$. Compose with the already constructed unit into $P_{\mathrm{cell}}Y_m(V^N)$; represented evaluation gives the new attaching map $F_{V^N}^JA\to P_{\mathrm{cell}}Y_m$. Attach the corresponding free closed inclusion and induce the next unit by the pushout property. Closed free inclusions and closed level colimits construct every stage and the union. This is the explicit cellular construction, not a general CGWH coend construction.

## Depends on

- [Sequential closed free presentations](sequential-closed-free-presentation.md)
- [Prolongation of a represented normal-fixed diagram](free-fixed-representation-prolongation.md)

## Proof depends on

- [Closed cell colimits of Thom diagram spaces](closed-thom-diagram-colimits.md)
- [Free Thom diagrams preserve closed inclusions](free-thom-diagram-closed-inclusions.md)

## Sources

- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the AMS 159, no. 755 (2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), V Definition4.3 and proof of Proposition4.5 p78.
- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, Model categories of diagram spectra, Proceedings of the London Mathematical Society (3) 82 (2001), 441–512 — [checked source](https://www.math.uni-bonn.de/~schwede/MMSS.pdf), Proposition3.2 p450 and proof in §23 pp508–509.
- J. Peter May, A Concise Course in Algebraic Topology, University of Chicago Press, 1999 — [checked source](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter5 §§1–2 pp39–41, closed pushouts and closed sequential unions.
