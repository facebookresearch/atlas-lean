# A Wang tiling satisfies the epistemic tile-matching formula

Let $\lambda$ be a valid quadrant tiling from the finite tile set $\Gamma$. In the [epistemic checkerboard model of $\lambda$](wang-tiling-checkerboard-model.md), its distinguished world $(0,0,m)$ satisfies the [tile-matching formula $T_\Gamma$](wang-tiling-formula.md).

## Depends on

- [Epistemic checkerboard model of a Wang tiling](wang-tiling-checkerboard-model.md)
- [Epistemic formula for Wang tile matching](wang-tiling-formula.md)
- [Satisfaction in an epistemic model](sat.md)

## Proof depends on

None.

## Proof sketch

Every world has exactly one colour atom, so $\mathrm{oneCol}$ holds. The tile $\lambda(i,j)$ works simultaneously for all four sides in the square agent's class at $(i,j)$, so $\mathrm{tile}_\Gamma$ holds. The two worlds in each non-singleton side class of the edge agent have the same colour by the matching condition of $\lambda$; the centre class has the fixed centre colour. Thus the edge agent knows the colour at every world, and $\mathrm{match}$ holds.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), proof of Lemma 6.3, pp. 38–39, checks 1–4 (the three components of the tile-matching constraint).
