# Bessel potential spaces

Let $E$ be a finite-dimensional real inner product space with its Borel sets and Lebesgue volume, $F$ a complex Banach space, $s∈ℝ$, and $1≤p≤∞$. An element of the Bessel potential space consists of an $F$-valued tempered distribution $u$ and an $L^p(E;F)$ element $v$ (an almost-everywhere equivalence class of functions) such that the order-$s$ Bessel potential of $u$ equals the tempered distribution induced by $v$. Here the Bessel potential is the Fourier multiplier with symbol $ξ↦(1+‖ξ‖^2)^{s/2}$, where $ξ∈E$ is the frequency variable.

## Idea

At order zero the multiplier is the identity. The stored $L^p$ element then represents the original distribution; at other orders it represents the distribution after applying the multiplier.

## Statements

- [A distribution with a specified integrable Bessel potential](a-distribution-with-a-specified-integrable-besse.md) (`BesselPotentialSpace`)

## In Mathlib

- [`TemperedDistribution.besselPotential`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/Sobolev.lean#L72 "TemperedDistribution.besselPotential") — the multiplier used to define the Bessel potential (`Mathlib/Analysis/Distribution/Sobolev`).
