# Every `k`-window of a covered interval lies in one read

Let `1 ≤ k`, let `R` be a finite
set of read intervals and let `I = [I₁, I₂)` be covered (`IsCoveredInterval R k I`). For every
position `p` with `I₁ ≤ p` and `p + k ≤ I₂`, some read `r ∈ R` contains the window `[p, p + k)`: `r₁
≤ p` and `p + k ≤ r₂`.

## Sources

- derived from A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs: consecutive read intervals overlap by at least `k - 1`).
