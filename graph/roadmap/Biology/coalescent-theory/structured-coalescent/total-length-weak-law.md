# Weak law for the site frequency spectrum of coalescing Brownian motion

Start `n` coalescing
Brownian particles from the ordered grid on the line or on the circle (`Drivers n`), and let `Lₙ,ₘ`
(`totalLength g m`) be the total length of the branches of their genealogy that support exactly `m`
particles. On the line and on the circle, for each fixed `m ≥ 1`, `n Lₙ,ₘ` converges to one in
probability. Only each row's law enters this formulation; no coupling between different sample sizes
is assumed. The real deviation uses `Lₙ,ₘ.toReal`; zero is assigned to the finitely many rows
`n ≤ m`. Almost-sure finiteness in each proper row is the separate assertion `properLength_regular`,
not a conclusion of this limit.

## Sources

- Y. Shuai, “The site frequency spectrum for coalescing Brownian motion”, *Stochastic Processes and their Applications* 180 (2025), 104521, Theorem 1.1 (numbering of arXiv:2308.07533v1).
