# Spike Chain

A chain with unbounded memory, specified by onset `n0`, spontaneous potential
`φsp`, stimulus tangent `δφ`, spontaneous Gibbs measure `μsp`, and interpolated
Gibbs measures `μ ε`, with the following conditions.

`μsp_prob` and `μ_prob` require `μsp` and every `μ ε` to be probability measures;
`μ_zero` requires `μ 0 = μsp`. The stimulus vanishes at every time `r ≤ n0`
(`δφ_past`). The potentials are causal: `φsp n` depends only on coordinates `ω k`
with `k ≤ n` (`φsp_local`), and `δφ r` only on coordinates with `k ≤ r`
(`δφ_local`), allowing dependence on the entire past.

The spontaneous transition weights sum to one (`φsp_normalized`), and their
weighted stimulus tangents sum to zero (`δφ_firstOrder_normalized`). The
spontaneous potential is time-homogeneous (`φsp_timeHomog`), every time shift is
measurable (`timeShift_meas`), and `μsp` is shift-invariant (`μsp_stationary`).

Past-continuity (`φsp_cont`, `δφ_cont`) means that for each fixed time, train `ω`,
and positive tolerance, there is a window length `K` such that every train `ω'`
agreeing with `ω` throughout the terminal window `[n - K, n]` (or `[r - K, r]`)
has potential value within that tolerance. The length may depend on the fixed
time, train, and tolerance; the bound holds for all trains agreeing on that window.

`cons_sp` and `cons_fam` require consistency of `μsp` with `φsp` and of every
`μ ε` with the normalized interpolated potential `phiFam`. `unique_sp` and
`unique_fam` require uniqueness among probability measures consistent with the
respective potentials.
